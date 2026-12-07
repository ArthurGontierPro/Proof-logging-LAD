CFLAGS = -O3 -Wall -fstrict-aliasing -std=gnu99

test:main
	@echo
	@echo "Test: subgraph isomorphism"
	./main -p pattern.txt -t target.txt  

main:src/main.c src/allDiff.c src/graph.c src/lad.c src/domains.c src/clique.c src/heuristic.c src/nogoods.c src/random.c src/sparseSet.c
	$(CC) $(CFLAGS) src/main.c -o $@
