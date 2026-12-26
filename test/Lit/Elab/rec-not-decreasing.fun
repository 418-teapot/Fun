// RUN: %fun --verify-diagnostics %s

#[decreases(n)]
fun bad(n: u64) -> u64 {
  if n == 0 {
    0
  } else {
    // expected-error@+1 {{elab error: cannot prove decreases contract}}
    bad(n)
  }
}

fun main() -> u64 {
  bad(3)
}
