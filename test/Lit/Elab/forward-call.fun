// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: unknown or forward-referenced function `g`}}
fun f() -> u64 { g() }
fun g() -> u64 { 1 }
fun main() -> u64 { f() }
