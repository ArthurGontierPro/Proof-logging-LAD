# Proof logging

With `-P FILE`, LAD writes a proof of its answer in the format of the
[VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) proof checker. A checker can
then confirm the answer without trusting LAD: that the solution it found is one, that
there is no solution when it says so, or, with `-a`, that it found them all.

    ./main -p pattern.txt -t target.txt -c 0 -n -P out.pbp -O model.opb

The proof refers to a pseudo-Boolean model of the problem, in which `x<p>_<t>` is true
when pattern vertex `p` is mapped to target vertex `t`. This model is the one written by
`cake_pb_iso`, the formally verified encoder of
[CakePB](https://gitlab.com/MIAOresearch/software/cakepb). `-O FILE` writes the same model
byte for byte, which is convenient when `cake_pb_iso` is not at hand. To rely on the
verified encoder, check the proof against the output of `cake_pb_iso`.

## What is covered

Every inference LAD makes with `-c 0 -n` is justified in the proof: degrees,
neighbourhood degree sequences, paths of length 2, the all-different constraint, the
LAD filter, forward checking, the search with its restarts, and the size test made before
the search. This holds for every filtering level (`-f 0`, `-f 1`, `-f 2`). A proof
contains no unchecked assertion. The reasons written in a subtree are deleted once the
subtree is refuted, so the checker only keeps what the current branch needs.

`-P` refuses, with an error, what it does not cover:

* clique filtering (`-c` greater than 0),
* the special cases of clique patterns and targets (use `-n`),
* directed graphs,
* `-a` when the pattern has isolated vertices.

When the time limit is reached, the unfinished proof is deleted.

## Checking a proof

Two programs are needed:

* `veripb`, the VeriPB checker (version 3);
* `cake_pb_iso`, built with `make cake_pb_iso` in the `graph` folder of CakePB, which
  needs only a C compiler.

Give their paths in `VPB` and `ISO`, or put them on the `PATH`. Then

    proof/verify.sh pattern.txt target.txt -c 0 -n

writes the model with `cake_pb_iso`, checks the proof with `veripb`, translates it with
`veripb --elaborate` into the smaller format of the verified checker, and checks that with
`cake_pb_iso`. `cake_pb_iso` reads the same graph format as LAD but more strictly: no blank
line at the end, and exactly as many successors as declared.

With `-a`, the model written by `-O` also lists the variables over which solutions are
counted, which `cake_pb_iso` does not write, so these proofs are checked with `veripb`
only.

`make prove-test` runs every case of `proof/tests/manifest.txt` through these checks,
and `make opb-test` checks that `-O` writes the same model as `cake_pb_iso`.
