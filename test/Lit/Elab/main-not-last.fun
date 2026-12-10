// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: `main` must be the last top-level function}}
fun main() -> u64 { 1 }
fun helper() -> u64 { 2 }
