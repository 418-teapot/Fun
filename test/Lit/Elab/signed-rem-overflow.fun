// RUN: %fun --verify-diagnostics %s

fun main() -> s8 {
  // expected-error@+1 {{signed remainder overflow for `s8`}}
  -128 % -1
}
