// RUN: %fun --verify-diagnostics %s

fun keep(comptime n: u64) -> u64 { 0 }

fun main(trap: Trap) -> u64 {
  // expected-error@+1 {{cannot call capability function `checked_add`}}
  keep(checked_add(1, 2, trap))
}
