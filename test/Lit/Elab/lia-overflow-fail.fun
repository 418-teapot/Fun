// RUN: %fun --verify-diagnostics %s

fun add_u8_fail(a: u8, b: u8, where a <= 200, where b <= 100) -> u8 {
  // expected-error@+1 {{cannot prove contract `(le a (wrapping_sub 255 b))`}}
  a + b
}

fun main() -> u8 {
  0
}
