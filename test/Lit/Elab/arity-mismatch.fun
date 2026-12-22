// RUN: %fun --verify-diagnostics %s

fun add2(a: u64, b: u64) -> u64 { wrapping_add(a, b) }
// expected-error@+1 {{elab error: function `add2` expects 2 argument(s)}}
fun main() -> u64 { add2(1) }
