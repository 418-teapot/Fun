// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{function `checked_div` expects 3 argument(s), got 2}}
  checked_div(10, 2)
}
