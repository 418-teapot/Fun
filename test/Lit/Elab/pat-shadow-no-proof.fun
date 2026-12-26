// RUN: %fun --verify-diagnostics %s

fun bad(ordered: (x: u64, y: u64, where x <= y)) -> u64 {
  let (a, b) = ordered;
  let a: u64 = 999;
  // expected-error@+1 {{cannot prove contract `(le 999 ordered.1)`}}
  b - a
}

fun main() -> u64 { 0 }
