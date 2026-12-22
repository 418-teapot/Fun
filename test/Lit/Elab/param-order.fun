// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: parameter `x` is out of order}}
fun bad(using trap: Trap, x: u64) -> u64 { x }
fun main() -> u64 { 0 }
