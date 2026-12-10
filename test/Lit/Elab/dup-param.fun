// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: duplicate parameter name `x`}}
fun f(x: u64, x: u64) -> u64 { x }
fun main() -> u64 { f(1, 2) }
