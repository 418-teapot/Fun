// RUN: %fun --verify-diagnostics %s

fun bad(a: s8, b: s8, where b != 0) -> s8 {
  // expected-error@+1 {{cannot prove signed division no-overflow contract}}
  a / b
}

fun main() -> s8 {
  0
}
