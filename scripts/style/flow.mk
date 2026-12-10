EDITORCONFIG_CHECKER ?= editorconfig-checker

STYLE_FILES := Makefile lakefile.toml .gitignore .editorconfig \
	scripts src tools test proof

.PHONY: style-check

style-check:
	$(EDITORCONFIG_CHECKER) $(STYLE_FILES)
