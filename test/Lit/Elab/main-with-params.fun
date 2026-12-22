// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: `main` must take zero value parameters}}
fun main(x: u64) -> u64 { x }
