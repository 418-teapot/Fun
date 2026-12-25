// RUN: %fun --verify-diagnostics %s

fun bad(x: u8) -> u8 {
  // expected-error@+1 {{cannot prove contract `(le x 254)`}}
  x + 1
}

fun main() -> u8 {
  0
}
