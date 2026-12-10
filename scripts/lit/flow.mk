LIT ?= lit
FILECHECK ?= FileCheck
NOT ?= not

LIT_SUITES := test/Lit

.PHONY: lit-test lit-clean

lit-test: lean
	FILECHECK='$(FILECHECK)' NOT='$(NOT)' $(LIT) $(LIT_SUITES)

lit-clean:
	rm -rf -- .lake/lit
