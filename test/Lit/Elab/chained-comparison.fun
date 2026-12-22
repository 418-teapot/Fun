// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{parse error: comparison operators cannot be chained}}
  let b: bool = 1 < 2 < 3;
  0
}
