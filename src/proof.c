// Proof logging for LAD.
// It is distributed under the CeCILL-B FREE SOFTWARE LICENSE
// see http://www.cecill.info/licences/Licence_CeCILL-B_V1-en.html for more details
//
// VeriPB proof logging for LAD (-P FILE), and the pseudo-Boolean model the proof
// refers to (-O FILE).  See PROOF.md for how to check a proof.
//
// The proof refers to the constraints of the subgraph isomorphism model written by
// cake_pb_iso, the formally verified encoder of CakePB (proofOpb writes the same
// model byte for byte):
//   variables  x<p>_<t>                 (pattern vertex p mapped to target t)
//   labels     al1<a>  am1<a>  inj<u>  adj<a>_<u>_<b>
//
// Shape of the proof, the same as the Glasgow Subgraph Solver's:
//  - Nothing is written for a removal that unit propagation finds by itself
//    (injectivity, adjacency, and everything that follows from reasons already
//    written).  A filter that is stronger than unit propagation writes a *reason*:
//    one constraint that makes the removal propagate.
//  - Reasons are tagged with the search depth they were written at (setlvl), and
//    wiped (wiplvl) as soon as the subtree they belong to is refuted.  The
//    refutation of a subtree is one clause "not all of these decisions", written
//    one level up so that it survives the wipe.
//  - Root-level removals are kept as unit clauses, and their derivations deleted.
//  - The proof is streamed straight to its file.  SAT truncates the file and writes
//    the solution alone.

char* provePath = NULL;   // -P FILE : path for the VeriPB proof, or NULL to disable
FILE* proofFile = NULL;   // the proof being written; NULL when not logging
long proofLine = 0;       // ConstraintID of the last constraint in VeriPB's database
int proofLevel = 0;       // level VeriPB currently tags constraints with
int proofMaxLevel = 0;    // largest level used so far (VeriPB cannot wipe one it has never seen)
int proofEnum = 0;        // -a : log every solution and conclude an enumeration

int* proofDecVar = NULL;  // decision stack: positive guesses (var=val) on the path
int* proofDecVal = NULL;
int  proofDecN = 0;

// proofMatchable[t] = 1 iff target t was in some pattern vertex's domain after
// initial (degree/NDS) filtering -- exactly the "matchable" test Gt2 uses when
// counting common neighbours.  Captured at init because mark[] is reused later.
char* proofMatchable = NULL;
char* proofUnit = NULL;           // [u*nt+v] : which unit clause ~x<u>_<v> has been derived, if any
enum { UNIT_NONE, UNIT_DEG, UNIT_NDS, UNIT_LOOP, UNIT_P2DOM, UNIT_NBR, UNIT_ASG };
const char* proofUnitLabel[] = { "", "deg", "nds", "loop", "p2dom", "nbr", "asg" };
int* proofStamp = NULL;           // scratch marks over target vertices
int proofStampN = 0;
int* proofCount = NULL;
char* proofFixed = NULL;          // proofFixed[u] : @ladfix<u>, the value of u at the root, has been derived
int* proofSccDone = NULL;         // SCC ids whose Hall reason the current GAC call wrote
int proofSccStamp = 0;

// Labels of derived steps: @lad<construct><n>, so that a tool reading the proof can
// tell which part of LAD wrote each step.
long proofLblN = 0;
#define LBL(name) fprintf(proofFile, "@lad%s%ld ", name, proofLblN++)

// --- a set of 64-bit keys, for lemmas that are derived at most once -------------
typedef struct { unsigned long long* tab; size_t cap, nb; } ProofSet;
ProofSet proofLoopFixed = {NULL,0,0};   // (a,u,b)     : @ladlf<a>_<u>_<b> derived
ProofSet proofPairs = {NULL,0,0};       // (u,v,u2,v2) : paths-2 pair clause derived

bool proofSetAdd(ProofSet* s, unsigned long long key){
    // add key; return true if it was not already there
    key++; // 0 = empty slot
    if (2*(s->nb+1) > s->cap){
        size_t oldCap = s->cap;
        unsigned long long* old = s->tab;
        s->cap = oldCap ? 2*oldCap : 1024;
        s->tab = (unsigned long long*)calloc(s->cap, sizeof(unsigned long long));
        for (size_t i = 0; i < oldCap; i++){
            if (!old[i]) continue;
            size_t h = (old[i]*0x9E3779B97F4A7C15ULL >> 20) & (s->cap-1);
            while (s->tab[h]) h = (h+1) & (s->cap-1);
            s->tab[h] = old[i];
        }
        free(old);
    }
    size_t h = (key*0x9E3779B97F4A7C15ULL >> 20) & (s->cap-1);
    while (s->tab[h]){
        if (s->tab[h] == key) return false;
        h = (h+1) & (s->cap-1);
    }
    s->tab[h] = key;
    s->nb++;
    return true;
}

// --- header, levels, end of file -----------------------------------------------

long proofNbConstraints(){
    // Number of constraints in the model of (Gp, Gt):
    //   al1: |Gp|   am1: |Gp|   inj: |Gt|   adj: |Gt| * sum_a |neighbours_p(a)|
    // The model keeps self-loops in a vertex's neighbour list while LAD
    // strips them into isLoop[], so  sum_a |neighbours_p(a)| = 2*nbEdges + #loops.
    long loops = 0;
    for (int a = 0; a < Gp->nbVertices; a++)
        if (Gp->isLoop[a]) loops++;
    long adjPerTarget = 2L * Gp->nbEdges + loops;
    return (long)Gp->nbVertices            // al1
         + (long)Gp->nbVertices            // am1
         + (long)Gt->nbVertices            // inj
         + (long)Gt->nbVertices * adjPerTarget;  // adj
}

void proofFatal(const char* msg){
    fprintf(stderr, "ERROR: proof logging: %s\n", msg);
    if (proofFile){ fclose(proofFile); unlink(provePath); }
    exit(1);
}

bool isSymmetric(Tgraph* g){
    // true if every edge i->j comes with j->i (adjacency lists are sorted)
    for (int i=0; i<g->nbVertices; i++)
        for (int j=0; j<g->nbAdj[i]; j++){
            int u = g->adj[i][j];
            if (bsearch(&i, g->adj[u], g->nbAdj[u], sizeof(int), cmp) == NULL) return false;
        }
    return true;
}

void proofOpen(){
    proofFile = fopen(provePath, "w");
    if (proofFile == NULL){
        fprintf(stderr, "ERROR: cannot open proof file %s\n", provePath);
        exit(1);
    }
    setvbuf(proofFile, NULL, _IOFBF, 1<<20);
    proofLine = proofNbConstraints();
    proofLevel = 0;
    proofMaxLevel = 0;
    fprintf(proofFile, "pseudo-Boolean proof version 3.0\n");
    fprintf(proofFile, "f %ld;\n", proofLine);
}

void proofClose(const char* conclusion){
    fprintf(proofFile, "output NONE;\n");
    fprintf(proofFile, "conclusion %s;\n", conclusion);
    fprintf(proofFile, "end pseudo-Boolean proof;\n");
    if (ferror(proofFile)) proofFatal("write error");
    FILE* f = proofFile;
    proofFile = NULL;
    if (fclose(f)){ // e.g. disk full: never leave a truncated proof behind
        unlink(provePath);
        fprintf(stderr, "ERROR: proof logging: write error\n");
        exit(1);
    }
}

void proofConclude(){
    // The last constraint written is a contradiction (modulo logged solutions).
    char s[64];
    if (proofEnum) snprintf(s, sizeof s, "ENUMERATION_COMPLETE %d : %ld", nbSol, proofLine);
    else snprintf(s, sizeof s, "UNSAT");
    proofClose(s);
}

void proofStart(){
    // Called once both graphs are known, before any filtering.
    if (!provePath) return;
    proofEnum = !firstSol;
    proofOpen();
    proofDecVar = (int*)malloc(sizeof(int) * (Gp->nbVertices+1));
    proofDecVal = (int*)malloc(sizeof(int) * (Gp->nbVertices+1));
    proofDecN = 0;
    proofMatchable = (char*)calloc(Gt->nbVertices, 1);
    proofUnit = (char*)calloc((size_t)Gp->nbVertices * Gt->nbVertices, 1);
    proofStamp = (int*)calloc(Gt->nbVertices, sizeof(int));
    proofCount = (int*)calloc(Gt->nbVertices, sizeof(int));
    proofFixed = (char*)calloc(Gp->nbVertices, 1);
    proofSccDone = (int*)calloc(Gt->nbVertices+2, sizeof(int));
}

void proofSetLevel(int l){
    if (l == proofLevel) return;
    fprintf(proofFile, "setlvl %d;\n", l);
    proofLevel = l;
    if (l > proofMaxLevel) proofMaxLevel = l;
}

void proofWipe(int l){ if (l <= proofMaxLevel) fprintf(proofFile, "wiplvl %d;\n", l); }

void proofSetMatchable(){
    // Called from initDomains once all domains are built: snapshot which targets
    // are matchable (mark[t]==tmark) before mark[] is reused by the matchers.
    if (!proofFile) return;
    for (int t = 0; t < Gt->nbVertices; t++)
        proofMatchable[t] = (mark[t] == tmark);
}

void proofWriteDecisions(){
    for (int i = 0; i < proofDecN; i++)
        fprintf(proofFile, " 1 ~x%d_%d", proofDecVar[i], proofDecVal[i]);
}

void proofPush(int u, int v){
    if (proofFile){ proofDecVar[proofDecN] = u; proofDecVal[proofDecN] = v; proofDecN++; }
}
void proofPop(){ if (proofFile && proofDecN > 0) proofDecN--; }

// --- writing pol lines ----------------------------------------------------------

bool proofPolFirst;

void proofPol(const char* label){ // start "@lad<label><n> pol"
    LBL(label);
    fprintf(proofFile, "pol");
    proofPolFirst = true;
}
void proofPlus(){ // after each term
    if (!proofPolFirst) fprintf(proofFile, " +");
    proofPolFirst = false;
}
void proofTermAl1(int a){ fprintf(proofFile, " @al1%d", a); proofPlus(); }
void proofTermAm1(int a){ fprintf(proofFile, " @am1%d", a); proofPlus(); }
void proofTermInj(int t){ fprintf(proofFile, " @inj%d", t); proofPlus(); }
void proofTermId(long id){ fprintf(proofFile, " %ld", id); proofPlus(); }
void proofTermAdj(int a, int u, int b){
    // a -> u forces b into N_t(u), without u itself (see proofNeedAdj)
    fprintf(proofFile, Gt->isLoop[u] ? " @ladlf%d_%d_%d" : " @adj%d_%d_%d", a, u, b);
    proofPlus();
}
bool proofTermUnit(int u, int v){
    // add the root unit ~x_{u,v}; false if there is none
    char k = proofUnit[(size_t)u*Gt->nbVertices + v];
    if (k == UNIT_NONE) return false;
    fprintf(proofFile, " @lad%s%d_%d", proofUnitLabel[(int)k], u, v); proofPlus();
    return true;
}
long proofPolEnd(bool saturate){
    fprintf(proofFile, saturate ? " s ;\n" : " ;\n");
    return ++proofLine;
}

void proofNeedAdj(int a, int u, int b){
    // The encoding keeps a target self-loop in @adj<a>_<u>_<b>, as the stray literal
    // x<b>_<u>, which no counting argument over LAD's (loop-stripped) neighbour lists
    // cancels.  a and b are distinct, so injectivity removes it: derive the loop-free
    // form once, at level 0.  To be called before the pol that uses proofTermAdj.
    if (!Gt->isLoop[u]) return;
    unsigned long long key = ((unsigned long long)a*Gt->nbVertices + u)*Gp->nbVertices + b;
    if (!proofSetAdd(&proofLoopFixed, key)) return;
    proofSetLevel(0);
    proofPol("lfpol");
    proofTermInj(u);
    fprintf(proofFile, " @adj%d_%d_%d", a, u, b); proofPlus();
    long id = proofPolEnd(true);
    fprintf(proofFile, "@ladlf%d_%d_%d ia 1 ~x%d_%d", a, u, b, a, u);
    for (int i = 0; i < Gt->nbAdj[u]; i++) fprintf(proofFile, " 1 x%d_%d", b, Gt->adj[u][i]);
    fprintf(proofFile, " >= 1 : %ld ;\ndel id %ld ;\n", id, id);
    proofLine++;
}

void proofRootUnit(int u, int v, int kind, long id){
    // conclude ~x_{u,v} from constraint id, which is not needed any more
    proofUnit[(size_t)u*Gt->nbVertices + v] = kind;
    fprintf(proofFile, "@lad%s%d_%d ia 1 ~x%d_%d >= 1 : %ld ;\ndel id %ld ;\n",
            proofUnitLabel[kind], u, v, u, v, id, id);
    proofLine++;
}

// --- removals at the root: degrees, neighbourhood degree sequences, loops --------

void proofNeedDeg(int u, int v){
    // deg(u) > deg(v): u's neighbours cannot injectively map into v's neighbours.
    // Derive the unit ~x<u>_<v>, labelled @laddeg<u>_<v>, once: sum the adjacency
    // constraints of u's neighbours given u=v against the injectivity of v's
    // neighbours (the IJCAI 2020 Hall argument).
    if (proofUnit[(size_t)u*Gt->nbVertices + v]) return;
    // deg(v)+1 neighbours are enough to overflow
    int nb = Gt->nbAdj[v]+1;
    for (int i = 0; i < nb; i++) proofNeedAdj(u, v, Gp->adj[u][i]);
    proofSetLevel(0);
    proofPol("degpol");
    for (int i = 0; i < nb; i++) proofTermAdj(u, v, Gp->adj[u][i]);
    for (int i = 0; i < Gt->nbAdj[v]; i++) proofTermInj(Gt->adj[v][i]);
    proofRootUnit(u, v, UNIT_DEG, proofPolEnd(true));
}

void proofNDSElim(int u, int v){
    // Neighbourhood-degree-sequence exclusion: for some degree threshold k, u has
    // MORE neighbours of degree >= k than v does.  A pattern vertex of degree >= k
    // can only map to a target vertex of degree >= k (a degree removal), so u's
    // deg>=k neighbours must map injectively into v's deg>=k neighbours: overflow.
    if (!proofFile) return;
    int md = Gp->maxDegree;
    int muL[md + 1], mvL[md + 1];
    for (int i = 0; i <= md; i++){ muL[i] = 0; mvL[i] = 0; }
    for (int i = 0; i < Gp->nbAdj[u]; i++) muL[Gp->nbAdj[Gp->adj[u][i]]]++;
    for (int i = 0; i < Gt->nbAdj[v]; i++){ int d = Gt->nbAdj[Gt->adj[v][i]]; mvL[d < md ? d : md]++; }
    int k = 0, total = 0;             // failing threshold (as LAD computes it)
    for (int j = md; j >= 1; j--){ total += mvL[j] - muL[j]; if (total < 0){ k = j; break; } }
    if (k == 0) proofFatal("no failing threshold in a degree-sequence removal");

    // 1. the degree removals ~x_{n,w}, n a deg>=k neighbour of u, w a deg<k neighbour of v
    int need = 1; // number of deg>=k neighbours of v, plus one: enough to overflow
    for (int b = 0; b < Gt->nbAdj[v]; b++) if (Gt->nbAdj[Gt->adj[v][b]] >= k) need++;
    int sub[need], nbSub = 0;
    for (int a = 0; a < Gp->nbAdj[u] && nbSub < need; a++)
        if (Gp->nbAdj[Gp->adj[u][a]] >= k) sub[nbSub++] = Gp->adj[u][a];
    for (int i = 0; i < nbSub; i++){
        proofNeedAdj(u, v, sub[i]);
        for (int b = 0; b < Gt->nbAdj[v]; b++)
            if (Gt->nbAdj[Gt->adj[v][b]] < k) proofNeedDeg(sub[i], Gt->adj[v][b]);
    }
    // 2. the Hall sum, then the unit
    proofSetLevel(0);
    proofPol("ndspol");
    for (int i = 0; i < nbSub; i++) proofTermAdj(u, v, sub[i]);
    for (int i = 0; i < nbSub; i++)
        for (int b = 0; b < Gt->nbAdj[v]; b++)
            if (Gt->nbAdj[Gt->adj[v][b]] < k){
                fprintf(proofFile, " @laddeg%d_%d", sub[i], Gt->adj[v][b]); proofPlus();
            }
    for (int b = 0; b < Gt->nbAdj[v]; b++)
        if (Gt->nbAdj[Gt->adj[v][b]] >= k) proofTermInj(Gt->adj[v][b]);
    proofRootUnit(u, v, UNIT_NDS, proofPolEnd(true));
}

void proofInitElim(int u, int v){
    // A value excluded by the degree or loop test while initialising dom[u].
    if (!proofFile) return;
    if (Gp->nbAdj[u] > Gt->nbAdj[v]) proofNeedDeg(u, v);
    else {
        // loop: u has a self-loop, v does not.  @adj<u>_<v>_<u> (the self-loop,
        // which the encoder keeps as a neighbour) forces u onto a neighbour of v
        // given x_{u,v}; am1<u> pins u to v, and v is not its own neighbour.
        proofSetLevel(0);
        proofPol("looppol");
        fprintf(proofFile, " @adj%d_%d_%d", u, v, u); proofPlus();
        proofTermAm1(u);
        proofRootUnit(u, v, UNIT_LOOP, proofPolEnd(true));
    }
}

// --- paths of length 2 ------------------------------------------------------------

long proofPath2Pair(int u, int v, int u2, int v2){
    // u and u2 have more common neighbours than v and v2 have matchable ones, so
    // ~x_{u,v} or ~x_{u2,v2}.  Each common neighbour w of u,u2 is adjacent to both,
    // so @adj<u>_<v>_<w> and @adj<u2>_<v2>_<w> with @am1<w> put w on a common
    // neighbour of v,v2; injectivity over those gives the pigeonhole.  One pattern
    // neighbour more than there are holes is enough.  Writes the clause at the
    // current level and returns its id.
    int lvl = proofLevel;
    int need = Gt2[v][v2] + 1;
    int W[need], nb = 0;
    for (int i = 0; i < Gp->nbAdj[u] && nb < need; i++)
        if (Gp->edgeId[u2][Gp->adj[u][i]] >= 0) W[nb++] = Gp->adj[u][i];
    for (int i = 0; i < nb; i++){ proofNeedAdj(u, v, W[i]); proofNeedAdj(u2, v2, W[i]); }
    proofSetLevel(lvl);
    proofPol("p2pol");
    for (int i = 0; i < nb; i++){
        proofTermAdj(u, v, W[i]);
        proofTermAdj(u2, v2, W[i]);
        proofTermAm1(W[i]);
    }
    bool stray = false; // a literal left in the sum, falsified by propagation only
    for (int i = 0; i < Gt->nbAdj[v]; i++){
        int t = Gt->adj[v][i];
        if (Gt->edgeId[v2][t] < 0) continue;
        if (proofMatchable[t]) proofTermInj(t);
        else // in no domain
            for (int j = 0; j < nb; j++) if (!proofTermUnit(W[j], t)) stray = true;
    }
    long id = proofPolEnd(true);
    LBL("p2");
    if (stray)
        fprintf(proofFile, "rup 1 ~x%d_%d 1 ~x%d_%d >= 1 ;\n", u, v, u2, v2);
    else
        fprintf(proofFile, "ia 1 ~x%d_%d 1 ~x%d_%d >= 1 : %ld ;\n", u, v, u2, v2, id);
    fprintf(proofFile, "del id %ld ;\n", id);
    return ++proofLine;
}

long proofPath2Pairwise(int u, int v, int u2, int v2){
    // u=v removes v2 from dom[u2].  With no common neighbour on the target side
    // adjacency propagates it already -- unless v and v2 are adjacent and one of them
    // loops, as it is then a common neighbour in the encoding.  Otherwise derive the
    // pair clause, once for the whole proof.  Returns its id if it has just been written.
    if (!proofFile) return 0;
    if (Gt2[v][v2] == 0 && !(Gt->edgeId[v][v2] >= 0 && (Gt->isLoop[v] || Gt->isLoop[v2]))) return 0;
    unsigned long long a = (unsigned long long)u*Gt->nbVertices + v;
    unsigned long long b = (unsigned long long)u2*Gt->nbVertices + v2;
    unsigned long long n = (unsigned long long)Gp->nbVertices*Gt->nbVertices;
    if (!proofSetAdd(&proofPairs, a < b ? a*n + b : b*n + a)) return 0;
    proofSetLevel(0);
    return proofPath2Pair(u, v, u2, v2);
}

void proofAssignElim(int u, int v, int u2, int v2, long pair){
    // u is assigned to v, which removes v2 from dom[u2] by injectivity (v2==v), by
    // adjacency, or by the clause pair (0 if there is none).  Unit propagation finds it;
    // at the root, write the unit nevertheless, for later sums to cite.
    if (!proofFile || proofDecN > 0 || proofUnit[(size_t)u2*Gt->nbVertices + v2]) return;
    bool adj = v2 != v && Gp->edgeId[u][u2] >= 0;
    if (v2 != v && !adj && !pair) return;
    proofSetLevel(0);
    if (!proofFixed[u]){
        proofFixed[u] = 1;
        fprintf(proofFile, "@ladfix%d rup 1 x%d_%d >= 1 ;\n", u, u, v);
        proofLine++;
    }
    proofPol("asgpol");
    if (v2 == v) proofTermInj(v);
    else if (adj){
        fprintf(proofFile, " @adj%d_%d_%d", u2, v2, u); proofPlus();
        proofTermAm1(u);
    }
    else proofTermId(pair);
    fprintf(proofFile, " @ladfix%d", u); proofPlus();
    proofRootUnit(u2, v2, UNIT_ASG, proofPolEnd(true));
}

// Lemmas of the domination proofs: ids by (u2,k,z), for the current u.
typedef struct { unsigned long long key; long id; } ProofLemma;
ProofLemma* proofLemma = NULL;
size_t proofLemmaCap = 0, proofLemmaNb = 0;

ProofLemma* proofLemmaSlot(unsigned long long key){
    size_t h = (key*0x9E3779B97F4A7C15ULL >> 20) & (proofLemmaCap-1);
    while (proofLemma[h].id && proofLemma[h].key != key) h = (h+1) & (proofLemmaCap-1);
    return &proofLemma[h];
}

long proofPath2Lemma(int u2, int* W, int k, int z){
    // W[0..k-1] are neighbours of u2 (the first k common neighbours of the current u
    // and u2).  At most one of them is mapped to z, and if one is then u2 is mapped to a
    // neighbour of z:  sum_W x_{w,z} <= sum_{t in N(z)} x_{u2,t}.  From the k adjacency
    // constraints and the injectivity of z, by division.  Does not depend on u's value.
    if (2*(proofLemmaNb+1) > proofLemmaCap){
        size_t oldCap = proofLemmaCap;
        ProofLemma* old = proofLemma;
        proofLemmaCap = oldCap ? 2*oldCap : 1024;
        proofLemma = (ProofLemma*)calloc(proofLemmaCap, sizeof(ProofLemma));
        for (size_t i = 0; i < oldCap; i++)
            if (old[i].id) *proofLemmaSlot(old[i].key) = old[i];
        free(old);
    }
    unsigned long long key = ((unsigned long long)u2*(Gp->maxDegree+1) + k)*Gt->nbVertices + z;
    ProofLemma* l = proofLemmaSlot(key);
    if (l->id) return l->id;
    for (int i = 0; i < k; i++) proofNeedAdj(W[i], z, u2);
    proofSetLevel(1);
    LBL("p2amo");
    fprintf(proofFile, "ia");
    for (int i = 0; i < k; i++) fprintf(proofFile, " 1 ~x%d_%d", W[i], z);
    fprintf(proofFile, " >= %d : @inj%d ;\n", k-1, z);
    long amo = ++proofLine;
    proofPol("p2pol");
    for (int i = 0; i < k; i++) proofTermAdj(W[i], z, u2);
    if (k > 2) fprintf(proofFile, " %ld %d * + %d d ;\n", amo, k-1, k);
    else fprintf(proofFile, " %ld + %d d ;\n", amo, k);
    fprintf(proofFile, "del id %ld ;\n", amo);
    l->key = key;
    l->id = ++proofLine;
    proofLemmaNb++;
    return l->id;
}

void proofPath2Done(){
    // the domination checks of one pattern vertex are over
    if (!proofFile || proofLemmaNb == 0) return;
    proofWipe(1);
    memset(proofLemma, 0, proofLemmaCap*sizeof(ProofLemma));
    proofLemmaNb = 0;
}

void proofPath2Domination(int u, int v){
    // Init paths-2 domination (the NDS argument over common-neighbour counts): for
    // the failing threshold k, the pattern vertices having >= k common neighbours
    // with u (p_sub) must each map to a target having >= k common neighbours with v
    // (t_ok), and |p_sub| > |t_ok|.  For u2 in p_sub, take k common neighbours W of u
    // and u2.  Given u=v they are mapped into N(v), so summing the lemmas above over
    // z in N(v) gives  sum_t c_t x_{u2,t} >= k, with c_t the number of common neighbours
    // of v and t.  Subtracting (k-1) times "u2 has at most one image" leaves u2 in t_ok.
    if (!proofFile) return;
    int md = Gp->maxDegree;
    int muL[md + 1], mvL[md + 1];
    for (int i = 0; i <= md; i++){ muL[i] = 0; mvL[i] = 0; }
    for (int u2 = 0; u2 < Gp->nbVertices; u2++){
        if (u2 == u) continue;
        int c = Gp2[u][u2]; if (c > 0){ if (c > md) c = md; muL[c]++; }
    }
    // the values two steps away from v: matchable ones in two, the others in twoOut with
    // their number of matchable common neighbours with v in proofCount
    int two[Gt->nbVertices], nbTwo = 0;
    int twoOut[Gt->nbVertices], nbTwoOut = 0;
    proofStampN++;
    for (int i = 0; i < Gt->nbAdj[v]; i++){
        int z = Gt->adj[v][i];
        if (!proofMatchable[z]) continue;
        for (int j = 0; j < Gt->nbAdj[z]; j++){
            int t = Gt->adj[z][j];
            if (t == v) continue;
            if (proofStamp[t] == proofStampN){ proofCount[t]++; continue; }
            proofStamp[t] = proofStampN;
            proofCount[t] = 1;
            if (!proofMatchable[t]){ twoOut[nbTwoOut++] = t; continue; }
            two[nbTwo++] = t;
            int c = Gt2[v][t]; mvL[c > md ? md : c]++;
        }
    }
    int k = 0, total = 0;
    for (int j = md; j >= 1; j--){ total += mvL[j] - muL[j]; if (total < 0){ k = j; break; } }
    if (k == 0) proofFatal("no failing threshold in a paths-2 removal");
    int need = 1;
    for (int i = 0; i < nbTwo; i++) if (Gt2[v][two[i]] >= k) need++;

    int sub[need], m = 0;
    long ids[need];
    bool stray = false; // a literal left in the sums, falsified by propagation only
    int W[k], scratch = 2;
    long lemmas[Gt->nbAdj[v]+1];
    for (int u2 = 0; u2 < Gp->nbVertices && m < need; u2++){
        if (u2 == u || Gp2[u][u2] < k) continue;
        int nb = 0;
        for (int i = 0; nb < k; i++)
            if (Gp->edgeId[u2][Gp->adj[u][i]] >= 0) W[nb++] = Gp->adj[u][i];
        for (int i = 0; i < k; i++) proofNeedAdj(u, v, W[i]);
        for (int i = 0; i < Gt->nbAdj[v]; i++){
            int z = Gt->adj[v][i];
            if (!proofMatchable[z]) continue;
            if (k > 1) lemmas[i] = proofPath2Lemma(u2, W, k, z);
            else proofNeedAdj(W[0], z, u2);
        }
        proofSetLevel(scratch);
        proofPol("p2pol");
        for (int i = 0; i < k; i++) proofTermAdj(u, v, W[i]);
        for (int i = 0; i < Gt->nbAdj[v]; i++){
            int z = Gt->adj[v][i];
            if (proofMatchable[z]){
                if (k > 1) proofTermId(lemmas[i]); else proofTermAdj(W[0], z, u2);
            }
            else
                for (int j = 0; j < k; j++) if (!proofTermUnit(W[j], z)) stray = true;
        }
        fprintf(proofFile, " s");
        if (k > 2) fprintf(proofFile, " @am1%d %d * +", u2, k-1);
        else if (k == 2) proofTermAm1(u2);
        sub[m] = u2;
        ids[m++] = proofPolEnd(true);
    }
    proofPol("p2dompol");
    for (int i = 0; i < m; i++) proofTermId(ids[i]);
    for (int j = 0; j < m; j++) // values that are in no domain, and that the sums keep
        for (int i = 0; i < nbTwoOut; i++)
            if (proofCount[twoOut[i]] >= k && !proofTermUnit(sub[j], twoOut[i])) stray = true;
    for (int i = 0; i < nbTwo; i++) if (Gt2[v][two[i]] >= k) proofTermInj(two[i]);
    proofTermInj(v); // v is two steps away from itself, but u already takes it
    long id = proofPolEnd(true);
    proofSetLevel(0);
    if (stray){
        proofUnit[(size_t)u*Gt->nbVertices + v] = UNIT_P2DOM;
        fprintf(proofFile, "@ladp2dom%d_%d rup 1 ~x%d_%d >= 1 ;\n", u, v, u, v);
        proofLine++;
    }
    else proofRootUnit(u, v, UNIT_P2DOM, id);
    proofWipe(scratch);
}

// --- all-different and the LAD filter ------------------------------------------

void proofGacStart(){ proofSccStamp++; }

void proofAllDiffHall(int v, int* numU, int* numV){
    // Regin GAC deletion of v from a vertex in another SCC.  The SCC of v is a Hall
    // set: al1 of its pattern vertices against the injectivity of its values is a
    // tight sum, so every other vertex loses those values by unit propagation (and,
    // through nested SCCs, transitively).  One sum per SCC and GAC call.
    if (!proofFile) return;
    int scc = numV[v];
    if (proofSccDone[scc] == proofSccStamp) return;
    proofSccDone[scc] = proofSccStamp;
    proofSetLevel(proofDecN);
    proofPol("gac");
    for (int u2 = 0; u2 < Gp->nbVertices; u2++)
        if (mark3[u2] == tmark3 && numU[u2] == scc) proofTermAl1(u2);
    for (int v2 = 0; v2 < Gt->nbVertices; v2++)
        if (numV[v2] == scc) proofTermInj(v2);
    proofPolEnd(false);
}

void proofAllDiffFail(int u){
    // augmentingPath(u) failed: the reached targets (mark==tmark) cannot injectively
    // cover {u} together with the pattern vertices matched to them.
    if (!proofFile) return;
    proofSetLevel(proofDecN);
    proofPol("match");
    proofTermAl1(u);
    for (int v = 0; v < Gt->nbVertices; v++)
        if (mark[v] == tmark && tmate[v] >= 0) proofTermAl1(tmate[v]);
    for (int v = 0; v < Gt->nbVertices; v++)
        if (mark[v] == tmark) proofTermInj(v);
    proofPolEnd(false);
}

void proofLADBegin(int root){
    // Start the reason for a removal.  During search it stays until the subtree is
    // refuted; at the root it is replaced by the unit clause.
    proofSetLevel(root ? 0 : proofDecN);
    proofPol("nbrpol");
}

bool proofLADUnits(int g, int v){
    // at the root: add the units that remove from the sum the neighbours of v that are
    // not in the domain of g; false if propagation is needed for one of them
    bool ok = true;
    for (int i = 0; i < Gt->nbAdj[v]; i++)
        if (!isIn(Gt->adj[v][i], &dom[g]) && !proofTermUnit(g, Gt->adj[v][i])) ok = false;
    return ok;
}

void proofLADEnd(int u, int v, int root, bool clean){
    long id = proofPolEnd(root);
    if (root && clean) proofRootUnit(u, v, UNIT_NBR, id);
    else if (root){ // the sum needs propagation to conclude
        proofUnit[(size_t)u*Gt->nbVertices + v] = UNIT_NBR;
        fprintf(proofFile, "@ladnbr%d_%d rup 1 ~x%d_%d >= 1 ;\ndel id %ld ;\n", u, v, u, v, id);
        proofLine++;
    }
}

void proofLADFail(int u, int v, int g1, int* lltmate){
    // checkLAD(u,v) failed: u's neighbours can't be matched into v's neighbours.
    // From the failed findSAP, the reached girls R = {b2 : mark[b2]==tmark} and
    // the Hall set of boys S = {g1} + {lltmate[b2] : b2 in R} (all neighbours of u),
    // with |S| = |R|+1.  Each boy g2 in S maps (via @adj<u>_<v>_<g2>, given x_{u,v})
    // into a neighbour of v, confined by its domain to R; injectivity over R then
    // gives the violation.
    if (!proofFile) return;
    int S[Gp->nbAdj[u]+1], R[Gp->nbAdj[u]+1], nbS = 0, nbR = 0;
    S[nbS++] = g1;
    for (int i = 0; i < Gt->nbAdj[v]; i++){
        int b2 = Gt->adj[v][i];
        if (mark[b2] == tmark){ R[nbR++] = b2; S[nbS++] = lltmate[b2]; }
    }
    for (int i = 0; i < nbS; i++) proofNeedAdj(u, v, S[i]);
    int root = (proofDecN == 0);
    if (!root && nbR == 0) return; // g1 has no support: its adjacency constraint propagates
    bool clean = true;
    proofLADBegin(root);
    for (int i = 0; i < nbS; i++) proofTermAdj(u, v, S[i]);
    if (root) for (int i = 0; i < nbS; i++) if (!proofLADUnits(S[i], v)) clean = false;
    for (int i = 0; i < nbR; i++) proofTermInj(R[i]);
    proofLADEnd(u, v, root, clean);
}

void proofLADFailSimple(int u, int v, int u2){
    // checkLAD for a degree-1 u: its single neighbour u2 has no support in N(v), so
    // the model constraint @adj<u>_<v>_<u2> propagates the removal.  (Through a loop
    // on v it would need x_{u,v} first, hence the loop-free form.)
    if (!proofFile) return;
    proofNeedAdj(u, v, u2);
    if (proofDecN > 0) return;
    proofLADBegin(1);
    proofTermAdj(u, v, u2);
    bool clean = proofLADUnits(u2, v);
    proofLADEnd(u, v, 1, clean);
}

// --- search ---------------------------------------------------------------------

void proofNogoodElim(int u, int v){
    // A recorded branch empties a domain if u=v, so v is removed from dom[u].  This
    // takes one decision of lookahead, so it is not found by unit propagation alone.
    if (!proofFile) return;
    proofSetLevel(proofDecN);
    LBL("nogood");
    fprintf(proofFile, "rup 1 ~x%d_%d", u, v);
    proofWriteDecisions();
    fprintf(proofFile, " >= 1 ;\n");
    proofLine++;
}

void proofRefute(const char* label){
    // The current decisions are inconsistent, by propagation (leaf) or because every
    // value of the branching variable has been refuted (node).  Record it one level
    // up, then forget everything written below.
    if (!proofFile) return;
    int lvl = proofDecN > 0 ? proofDecN-1 : 0;
    proofSetLevel(lvl);
    LBL(label);
    fprintf(proofFile, "rup");
    proofWriteDecisions();
    fprintf(proofFile, " >= 1 ;\n");
    proofLine++;
    proofWipe(lvl+1);
}

void proofRestart(Tbranch* b){
    // The search is abandoned.  Its rightmost branch is a sequence of decisions, the
    // negative ones being refuted values: keep one clause for each of them, at level 0,
    // then forget the rest of the tree.
    if (!proofFile) return;
    proofDecN = 0;
    proofSetLevel(0);
    for (int j = 0; j < b->size; j++){
        if (b->val[j] >= 0) continue;
        LBL("restart");
        fprintf(proofFile, "rup 1 ~x%d_%d", b->var[j], -b->val[j]-1);
        for (int i = 0; i < j; i++)
            if (b->val[i] >= 0) fprintf(proofFile, " 1 ~x%d_%d", b->var[i], b->val[i]);
        fprintf(proofFile, " >= 1 ;\n");
        proofLine++;
    }
    proofWipe(1);
}

void proofFinish(){
    // The search is complete: solve(0) ended with the refutation of the empty set of
    // decisions, unless it stopped at the first solution (already written).
    if (!proofFile) return;
    proofConclude();
}

void proofRootFail(){
    // Filtering at the root proved that there is no (further) solution.
    if (!proofFile) return;
    proofDecN = 0;
    proofRefute("root");
    proofConclude();
}

void proofSolution(){
    // A complete assignment was found.  When one solution is enough it is the whole
    // proof: restart the file.  Otherwise log it at level 0, where it stays.
    if (!proofFile) return;
    if (!proofEnum){
        fclose(proofFile);
        proofOpen();
    }
    proofSetLevel(0);
    char used[Gt->nbVertices];
    memset(used, 0, Gt->nbVertices);
    fprintf(proofFile, proofEnum ? "solx" : "sol");
    // assigned (non-isolated) pattern vertices: their singleton domain value
    for (int u = 0; u < Gp->nbVertices; u++){
        if (Gp->nbAdj[u] == 0 && !Gp->isLoop[u]) continue;
        int v = dom[u].val[0];
        used[v] = 1;
        fprintf(proofFile, " x%d_%d", u, v);
    }
    // isolated pattern vertices are unconstrained except injectivity: map each to
    // any still-unused target (one always exists since vp <= vt).
    for (int u = 0, v = 0; u < Gp->nbVertices; u++){
        if (!(Gp->nbAdj[u] == 0 && !Gp->isLoop[u])) continue;
        while (v < Gt->nbVertices && used[v]) v++;
        used[v] = 1;
        fprintf(proofFile, " x%d_%d", u, v);
    }
    fprintf(proofFile, " ;\n");
    if (proofEnum) proofLine++;
    else proofClose("SAT");
}

void proofBailout(){
    // Gp cannot map into Gt by the up-front size/degree/edge test (main.c).
    if (!proofFile) return;
    if (Gp->nbVertices > Gt->nbVertices){
        // Pigeonhole: summing every al1 (each pattern vertex needs an image)
        // and every inj (each target is used at most once) cancels all literals
        // and leaves 0 >= |Gp|-|Gt| > 0, i.e. contradiction.
        proofPol("bail");
        for (int a = 0; a < Gp->nbVertices; a++) proofTermAl1(a);
        for (int u = 0; u < Gt->nbVertices; u++) proofTermInj(u);
        proofPolEnd(false);
    }
    else if (Gp->maxDegree > Gt->maxDegree){
        // The max-degree pattern vertex has degree > every target degree, so it
        // cannot map anywhere.
        int us = 0;
        while (us < Gp->nbVertices && Gp->nbAdj[us] != Gp->maxDegree) us++;
        for (int v = 0; v < Gt->nbVertices; v++) proofNeedDeg(us, v);
        LBL("bail"); fprintf(proofFile, "rup >= 1 ;\n");
        proofLine++;
    }
    else {
        // Edge pigeonhole: an injective mapping sends distinct pattern edges to
        // distinct target edges, so E_P <= E_T.  Sum deg_P(a)*al1<a> +
        // deg_T(u)*inj<u> to get  sum (deg_P(a)-deg_T(u)) x_{a,u} >= 2(E_P-E_T);
        // the degree removals ~x_{a,u} (deg_P(a)>deg_T(u)), weighted by
        // deg_P(a)-deg_T(u), cancel the positive terms, leaving 0 >= 2(E_P-E_T)>0.
        for (int a = 0; a < Gp->nbVertices; a++)
            for (int u = 0; u < Gt->nbVertices; u++)
                if (Gp->nbAdj[a] > Gt->nbAdj[u]) proofNeedDeg(a, u);
        proofPol("bail");
        for (int a = 0; a < Gp->nbVertices; a++)
            if (Gp->nbAdj[a] > 0){ fprintf(proofFile, " @al1%d %d *", a, Gp->nbAdj[a]); proofPlus(); }
        for (int u = 0; u < Gt->nbVertices; u++)
            if (Gt->nbAdj[u] > 0){ fprintf(proofFile, " @inj%d %d *", u, Gt->nbAdj[u]); proofPlus(); }
        for (int a = 0; a < Gp->nbVertices; a++)
            for (int u = 0; u < Gt->nbVertices; u++)
                if (Gp->nbAdj[a] > Gt->nbAdj[u]){
                    fprintf(proofFile, " @laddeg%d_%d %d *", a, u, Gp->nbAdj[a]-Gt->nbAdj[u]); proofPlus();
                }
        proofPolEnd(false);
        LBL("bail"); fprintf(proofFile, "rup >= 1 ;\n");
        proofLine++;
    }
    proofConclude();
}

// ---------------------------------------------------------------------------
// The pseudo-Boolean model (-O FILE), identical to the output of cake_pb_iso
// (proof/opb_test.sh compares the two).  A proof checked against this model is
// trusted only as far as this function is; to rely on the verified encoder, check
// it against the output of cake_pb_iso (proof/verify.sh).
//
// The two graph representations differ on loops only: cake_pb_iso keeps a vertex
// with a loop in its own neighbour list, LAD records it in isLoop[] (graph.c).
// proofOpbNeighbours puts it back, in sorted position.

char* opbPath = NULL;   // -O FILE : path for the OPB model, or NULL to disable

int proofOpbNeighbours(Tgraph* g, int i, int* out){
    // cake_pb_iso's neighbour list for vertex i: LAD's adj[i] (sorted, self-loop
    // stripped) with i re-inserted in ascending position when isLoop[i].
    int n = 0;
    if (g->isLoop[i]){
        int j = 0;
        while (j < g->nbAdj[i] && g->adj[i][j] < i) out[n++] = g->adj[i][j++];
        out[n++] = i;
        while (j < g->nbAdj[i]) out[n++] = g->adj[i][j++];
    }
    else
        for (int j = 0; j < g->nbAdj[i]; j++) out[n++] = g->adj[i][j];
    return n;
}

void proofOpb(){
    // Emit the CakePB subgraph-isomorphism encoding of (Gp, Gt).  Constraint
    // order is the encoder's: al1 (all pattern vertices), am1, inj (all target
    // vertices), then adj with TARGET u as the outer loop, pattern vertex a
    // next, and b ranging over N_p(a) ascending.
    if (!opbPath) return;
    FILE* f = fopen(opbPath, "w");
    if (f == NULL){
        printf("ERROR: cannot open OPB file %s\n", opbPath);
        exit(1);
    }
    int vp = Gp->nbVertices, vt = Gt->nbVertices;

    if (!firstSol){
        // Enumeration counts solutions over the preserved variables.  cake_pb_iso
        // writes no such line, so with -a the proof can be checked by VeriPB only.
        fprintf(f, "preserved:");
        for (int a = 0; a < vp; a++)
            for (int t = 0; t < vt; t++) fprintf(f, " x%d_%d", a, t);
        fprintf(f, " ;\n");
    }
    for (int a = 0; a < vp; a++){                  // @al1<a>: a gets an image
        fprintf(f, "@al1%d", a);
        for (int t = 0; t < vt; t++) fprintf(f, " 1 x%d_%d", a, t);
        fprintf(f, " >= 1 ;\n");
    }
    for (int a = 0; a < vp; a++){                  // @am1<a>: at most one image
        fprintf(f, "@am1%d", a);
        for (int t = 0; t < vt; t++) fprintf(f, " 1 x%d_%d", a, t);
        fprintf(f, " <= 1 ;\n");
    }
    for (int u = 0; u < vt; u++){                  // @inj<u>: u used at most once
        fprintf(f, "@inj%d", u);
        for (int a = 0; a < vp; a++) fprintf(f, " 1 ~x%d_%d", a, u);
        fprintf(f, " >= %d ;\n", vp - 1);
    }
    // @adj<a>_<u>_<b>: if a maps to u then its pattern-neighbour b maps into
    // N_t(u).  Both neighbour lists with their loops (proofOpbNeighbours).
    int* pn = (int*)malloc((Gp->maxDegree + 1) * sizeof(int));
    int* tn = (int*)malloc((Gt->maxDegree + 1) * sizeof(int));
    for (int u = 0; u < vt; u++){
        int ntn = proofOpbNeighbours(Gt, u, tn);
        for (int a = 0; a < vp; a++){
            int npn = proofOpbNeighbours(Gp, a, pn);
            for (int i = 0; i < npn; i++){
                int b = pn[i];
                fprintf(f, "@adj%d_%d_%d 1 ~x%d_%d", a, u, b, a, u);
                for (int j = 0; j < ntn; j++) fprintf(f, " 1 x%d_%d", b, tn[j]);
                fprintf(f, " >= 1 ;\n");
            }
        }
    }
    free(pn); free(tn);
    fclose(f);
}
