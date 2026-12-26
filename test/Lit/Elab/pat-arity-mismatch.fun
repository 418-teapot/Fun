// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  let p: (u64, u64) = (1, 2);
  // expected-error@+1 {{pattern arity mismatch: expected 2 element(s), got 3}}
  let (a, b, c) = p;
  a
}
