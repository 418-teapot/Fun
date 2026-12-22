// RUN: %fun --verify-diagnostics %s

fun main(using trap: Trap) -> u64 {
  // expected-error@+1 {{positional arguments must precede named arguments}}
  checked_add(1, trap: trap, 2)
}
