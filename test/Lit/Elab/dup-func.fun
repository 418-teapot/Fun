// RUN: %fun --verify-diagnostics %s

fun f() -> u64 { 1 }
// expected-error@+1 {{elab error: duplicate function name `f`}}
fun f() -> u64 { 2 }
fun main() -> u64 { f() }
