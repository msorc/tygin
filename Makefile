.DEFAULT_GOAL := help
BIN := tygin

.PHONY: help build test test-go vet fmt fmt-check lint check run install clean

help: ## Show this help
	@awk 'BEGIN{FS=":.*## "} /^[a-zA-Z_-]+:.*## /{printf "  \033[36m%-10s\033[0m %s\n",$$1,$$2}' $(MAKEFILE_LIST)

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

run: build ## Run a program: make run FILE=examples/hello.tygin
	./$(BIN) run $(FILE)

install: ## Install tygin into GOBIN
	go install ./cmd/tygin

clean: ## Remove the built binary
	rm -f ./$(BIN)
