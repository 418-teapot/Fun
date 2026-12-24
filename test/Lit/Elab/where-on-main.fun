// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: `main` cannot have `where` contracts}}
fun main(where true) -> u64 { 0 }
