// RUN: %fun --verify-diagnostics %s

#[unfold]
// expected-error@+1 {{elab error: recursive function cannot use `unfold`}}
#[decreases(n)]
fun f(n: u64) -> u64 {
  n
}

fun main() -> u64 {
  f(1)
}
