// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: attribute `unfold` takes no arguments}}
#[unfold()]
fun f() -> u64 { 1 }

fun main() -> u64 { f() }
