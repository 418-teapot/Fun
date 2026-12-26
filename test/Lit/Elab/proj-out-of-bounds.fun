// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  let p: (u64, u64) = (1, 2);
  // expected-error@+1 {{tuple index 2 out of bounds for tuple of size 2}}
  p.2
}
