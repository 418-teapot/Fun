// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{infix `+` is not enabled; use `wrapping_add`}}
  1 + 2
}
