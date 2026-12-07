CFLAGS = -O3 -Wall -fstrict-aliasing -std=gnu99

test:main
	@echo
	@echo "Test: subgraph isomorphism"
	./main -p pattern.txt -t target.txt  

main:src/main.c src/allDiff.c src/graph.c src/lad.c src/domains.c src/clique.c src/heuristic.c src/nogoods.c src/random.c src/sparseSet.c src/proof.c
	$(CC) $(CFLAGS) src/main.c -o $@

# Proof logging (see PROOF.md): every case of proof/tests/manifest.txt must be checked
# by veripb and cake_pb_iso, and the model written by -O must be cake_pb_iso's.
prove-test:main
	./proof/prove_test.sh

opb-test:main
	./proof/opb_test.sh

.PHONY: test prove-test opb-test
