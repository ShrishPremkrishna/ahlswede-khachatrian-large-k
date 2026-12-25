export SOURCE_DATE_EPOCH = 1798070400
export FORCE_SOURCE_DATE = 1

.PHONY: pdf
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build ak.tex
	cp build/ak.pdf paper/ak.pdf
