// RUN: %fun --verify-diagnostics %s

fun divide(a: u64, b: u64, where b != 0) -> u64 {
  a / b
}

fun bad(a: u64, b: u64) -> u64 {
  // expected-error@+1 {{elab error: cannot prove contract `(ne b 0)`}}
  divide(a, b)
}

fun main() -> u64 { 0 }
