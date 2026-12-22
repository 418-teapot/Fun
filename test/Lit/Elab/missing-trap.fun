// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{elab error: missing `Trap` capability}}
  checked_div(10, 2)
}
