// RUN: %fun --verify-diagnostics %s

fun f(trap: Trap, a: u64, b: u64) -> u64 {
  // expected-error@+1 {{if branch type depends on local branch premise}}
  if b == 0 {
    trap.abort()
  } else {
    trap.assert(a / b != 0)
  };
  0
}

fun main(trap: Trap) -> u64 {
  f(trap, 10, 2)
}
