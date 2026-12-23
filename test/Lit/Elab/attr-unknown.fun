// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: unknown attribute `foo`}}
#[foo]
fun f() -> u64 { 1 }

fun main() -> u64 { f() }
