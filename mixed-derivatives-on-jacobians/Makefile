PAPER := mixed-derivatives-on-jacobians
BUILD ?= .build
PYTHON ?= python3
export SOURCE_DATE_EPOCH := 1795824000
export FORCE_SOURCE_DATE := 1
export TZ := UTC

.PHONY: all check
all: output/pdf/$(PAPER).pdf

output/pdf/$(PAPER).pdf: paper/$(PAPER).tex Makefile
	mkdir -p "$(BUILD)" output/pdf
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD)" "$<"
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$(BUILD)" "$<"
	cp "$(BUILD)/$(PAPER).pdf" "$@"

check:
	$(PYTHON) -B checks/divisor_jets.py --long-example
	$(PYTHON) -B checks/mumford_jets.py --long both
	$(PYTHON) -B checks/branch_jets.py
	$(PYTHON) -B checks/cyclotomic_chain.py
	$(PYTHON) -B checks/genus_four.py
	$(PYTHON) -B checks/genus_seven.py
