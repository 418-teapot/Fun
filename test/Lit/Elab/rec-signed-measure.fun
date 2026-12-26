// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: decreases measure must have unsigned}}
#[decreases(n)]
fun bad(n: s64) -> s64 {
  n
}

fun main() -> s64 {
  bad(1)
}
