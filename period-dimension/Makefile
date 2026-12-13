PYTHON ?= python3

.PHONY: all check
all:
	$(PYTHON) -B tools/build_paper.py

check:
	$(PYTHON) -B checks/normalizations.py
	$(PYTHON) -B checks/interval_check.py
