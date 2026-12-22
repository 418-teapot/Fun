// RUN: %fun --verify-diagnostics %s

fun main(using trap: Trap) -> u64 {
  // expected-error@+1 {{elab error: unexpected named argument `trap`}}
  wrapping_add(1, 2, trap: trap)
}
