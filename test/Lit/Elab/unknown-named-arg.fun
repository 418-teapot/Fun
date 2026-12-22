// RUN: %fun --verify-diagnostics %s

fun div_val(a: u64, b: u64, using t: Trap) -> u64 {
  checked_div(a, b)
}

fun main(using trap: Trap) -> u64 {
  // expected-error@+1 {{elab error: unknown named argument `trap`}}
  div_val(10, 2, trap: trap)
}
