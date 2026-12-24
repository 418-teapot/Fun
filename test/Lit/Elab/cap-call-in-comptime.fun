// RUN: %fun --verify-diagnostics %s

fun keep(comptime n: u64) -> u64 { 0 }

fun bad(trap: Trap) -> u64 {
  trap.assert(true);
  0
}

fun main(trap: Trap) -> u64 {
  // expected-error@+1 {{cannot call capability function `bad`}}
  keep(bad(trap))
}
