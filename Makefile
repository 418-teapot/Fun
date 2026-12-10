FLOWS := lean lit style

.DEFAULT_GOAL := all

.PHONY: all build test check clean

all: check build test
build: lean
check: lean-check style-check
test: lean-test lit-test
clean: lean-clean lit-clean

include $(addsuffix /flow.mk,$(addprefix scripts/,$(FLOWS)))
