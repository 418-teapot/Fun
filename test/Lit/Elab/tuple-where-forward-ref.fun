// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: undefined variable `y`}}
fun bad(p: (x: u64, where x < y, y: u64)) -> u64 { 0 }
fun main() -> u64 { 0 }
