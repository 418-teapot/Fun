// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{elab error: infix `+` is not enabled}}
  1 + 2
}
