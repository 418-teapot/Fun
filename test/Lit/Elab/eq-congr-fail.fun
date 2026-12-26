// RUN: %fun --verify-diagnostics %s

fun f(x: u64) -> u64 {
  wrapping_add(x, 1)
}

fun need_eq(a: u64, b: u64, where a == b) -> u64 {
  a
}

fun ne_no_congr(x: u64, y: u64, where x != y) -> u64 {
  // expected-error@+1 {{cannot prove contract `(eq (f x) (f y))`}}
  need_eq(f(x), f(y))
}

fun main() -> u64 {
  0
}
