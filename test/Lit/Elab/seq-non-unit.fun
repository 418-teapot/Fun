// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{expected `unit`, `(unit, where ...)`, or `never`}}
  1;
  2
}
