#! The build system for ODBAS

#! the python executable to use
PYTHON := python3
#! the proof languages used (default: lean, agda, rocq)
LANGUAGES ?= $(shell $(PYTHON) tools/check.py --available)
#! the database file (sqlite)
DATABASE := public/odbas.db
#! the database but without the proofs, for most pages of the website
FACTS := build/facts.db.gz



.PHONY: all proofs db similar site dev test clean



#! everything: check the proofs, build the database, build the website into ./dist/
all: proofs db similar site

#! check the proofs with the provers that are installed
proofs:
	$(PYTHON) tools/check.py $(LANGUAGES)

#! generate the database (from the last `make proofs`)
db:
	$(PYTHON) tools/build_db.py $(DATABASE)

$(DATABASE) $(FACTS):
	$(MAKE) db

#! compute which algebras behave alike; OF=binary/int/add for one of them, OF=int for a structure
similar: $(DATABASE)
	@$(PYTHON) tools/similar.py $(OF)

#! update the website library packages
node_modules: package-lock.json
	npm ci
	@touch node_modules

#! build the website for deployment, in ./dist/
site: node_modules $(DATABASE) $(FACTS)
	npm run build

#! run the website on localhost, with hot-reloading as ./src/ changes
dev: node_modules $(DATABASE)
	npm run dev

#! run the test suite to ensure that the tools reject what they should
test:
	$(PYTHON) -m unittest discover -s tools -p 'test_*.py'
	node --test 'src/*.test.ts'

#! delete all generated files
clean:
	rm -rf build dist $(DATABASE) proofs/lean/.lake/build
	find proofs \
		\( -name '*.vo' \
		-o -name '*.vok' \
		-o -name '*.vos' \
		-o -name '*.glob' \
		-o -name '.*.aux' \
		-o -name '*.agdai' \) -delete
