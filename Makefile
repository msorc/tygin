.DEFAULT_GOAL := help
BIN := tygin

.PHONY: bench-check help build test test-go vet fmt fmt-check lint check run install site site-serve clean release publish-release fuzz

help: ## Show this help
	@awk 'BEGIN{FS=":.*## "} /^[a-zA-Z_-]+:.*## /{printf "  \033[36m%-15s\033[0m %s\n",$$1,$$2}' $(MAKEFILE_LIST)

build: ## Build the tygin compiler
	go build -o $(BIN) ./cmd/tygin

test: build ## Run examples/apps and tests/fail (needs z3)
	tests/run.sh

test-go: ## Run go test ./...
	go test ./...

vet: ## Run go vet
	go vet ./...

fmt: ## Format Go code
	gofmt -w .

fmt-check: ## Fail if Go code is not gofmt'd
	@test -z "$$(gofmt -l .)" || { gofmt -l .; exit 1; }

lint: vet fmt-check ## vet + format check

check: lint test test-go ## Everything: lint and all tests

run: build ## Run a program: make run FILE=examples/hello.tgn
	./$(BIN) run $(FILE)

install: ## Install tygin into GOBIN
	go install ./cmd/tygin

site: ## Generate the web site from docs/ into site/dist
	go run ./site -out site/dist

site-serve: ## Generate the site and serve it: make site-serve ADDR=:8080
	go run ./site -out site/dist -serve $(or $(ADDR),:8080)

release: ## Build release archives into dist/ (linux amd64/arm64, darwin arm64, windows amd64; needs network the first time)
	scripts/release.sh

publish-release: ## Push master, wait for CI, tag, wait for the archives, publish: make publish-release VERSION=v0.1.0 [DRAFT=1]
	@VERSION=$(VERSION) DRAFT=$(DRAFT) scripts/publish-release.sh

clean: ## Remove the built binary and the generated site
	rm -rf ./$(BIN) site/dist

bench-check: build ## Time `tygin check` of every example, app and std file (proof cache off)
	tests/bench_check.sh

fuzz: ## Look for holes in the checker with random programs: make fuzz N=500 SEED=1 JOBS=4 TIME=10m (docs/internals.md)
	go run ./tests/fuzz -n $(or $(N),500) -seed $(or $(SEED),1) -j $(or $(JOBS),4) -time $(or $(TIME),10m)
