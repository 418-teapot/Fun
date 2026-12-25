// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  let x: u64 = 1;
  // expected-error@+1 {{expected `unit`, `(unit, where ...)`, or `never`}}
  x;
  2
}
