// RUN: %fun --verify-diagnostics %s

fun bad(a: u64, b: u64) -> u64 {
  // expected-error@+1 {{elab error: cannot prove contract `(ne b 0)`}}
  a / b
}

fun main() -> u64 { 0 }
