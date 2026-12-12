.PHONY: build paper clean-paper

build:
	lake build

paper:
	cd paper && lualatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && lualatex -interaction=nonstopmode -halt-on-error main.tex

clean-paper:
	rm -f paper/main.aux paper/main.log paper/main.out
