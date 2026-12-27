# make            everything: check the proofs, build the database, build the site into dist/
# make dev        the site on localhost, reloading as src/ changes
# make db         only the database (from the last `make proofs`)
# make proofs     check the proofs with the provers that are installed
# make test       check that the tools reject what they should
#
# LANGUAGES="lean" make proofs    check some languages only; one that is missing is an error

PYTHON := python3

LANGUAGES ?= $(shell $(PYTHON) tools/check.py --available)
DATABASE  := public/odbas.db

.PHONY: all proofs db site dev test report clean

all: proofs db site

proofs:
	$(PYTHON) tools/check.py $(LANGUAGES)

db:
	$(PYTHON) tools/build_db.py $(DATABASE)

$(DATABASE):
	$(MAKE) db

node_modules: package-lock.json
	npm ci
	@touch node_modules

site: node_modules $(DATABASE)
	npm run build

dev: node_modules $(DATABASE)
	npm run dev

test:
	$(PYTHON) -m unittest discover -s tools -p 'test_*.py'
	node --test 'src/*.test.ts'

report: db
	@cat build/report.md

clean:
	rm -rf build dist $(DATABASE) proofs/lean/.lake/build
	find proofs \
		\( -name '*.vo' \
		-o -name '*.vok' \
		-o -name '*.vos' \
		-o -name '*.glob' \
		-o -name '.*.aux' \
		-o -name '*.agdai' \) -delete
