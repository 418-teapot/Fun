// RUN: %fun --verify-diagnostics %s

#[unfold]
// expected-error@+1 {{elab error: duplicate attribute `unfold`}}
#[unfold]
fun f() -> u64 { 1 }

fun main() -> u64 { f() }
