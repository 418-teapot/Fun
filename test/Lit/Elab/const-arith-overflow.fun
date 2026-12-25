// RUN: %fun --verify-diagnostics %s

fun main() -> u8 {
  // expected-error@+1 {{integer addition overflow for `u8`}}
  200 + 100
}
