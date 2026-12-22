// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: function may declare at most one `using`}}
fun two_traps(a: u64, using t1: Trap, using t2: Trap) -> u64 {
  checked_add(a, 1, trap: t1)
}

fun main(using trap: Trap) -> u64 {
  two_traps(1)
}
