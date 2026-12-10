// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: last top-level function must be `main`}}
fun helper() -> u64 { 1 }
