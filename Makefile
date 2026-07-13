CFLAGS = -O3 -Wall -fstrict-aliasing -std=c99

test:main
	@echo
	@echo "Test: subgraph isomorphism"
	./main -p pattern.txt -t target.txt  

main:main.c allDiff.c graph.c lad.c domains.c clique.c heuristic.c nogoods.c random.c sparseSet.c
	$(CC) $(CFLAGS) main.c -o $@
