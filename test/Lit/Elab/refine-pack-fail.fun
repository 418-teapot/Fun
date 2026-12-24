// RUN: %fun --verify-diagnostics %s

fun bad(x: u64) -> (r: u64, where r != 0) {
  // expected-error@+1 {{elab error: cannot prove contract `(ne x 0)`}}
  x
}

fun main() -> u64 { 0 }
