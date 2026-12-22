LAKE ?= lake

.PHONY: lean lean-check lean-test lean-clean

lean:
	$(LAKE) build

lean-check:
	$(LAKE) build --wfail Fun Proof fun test
	LEAN_SRC_PATH=. $(LAKE) shake
	$(LAKE) shake Proof
	$(LAKE) shake Runtime Core Main
	$(LAKE) env lean scripts/lean/check-axioms.lean

lean-test:
	$(LAKE) test

lean-clean:
	$(LAKE) clean
