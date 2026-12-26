// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: decreases cannot be used on capability}}
#[decreases(n)]
fun bad(n: u64, trap: Trap) -> u64 {
  trap.assert(n > 0);
  n
}

fun main(trap: Trap) -> u64 {
  bad(1, trap)
}
