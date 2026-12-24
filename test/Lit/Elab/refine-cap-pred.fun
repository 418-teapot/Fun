// RUN: %fun --verify-diagnostics %s

fun bad(trap: Trap) -> u64 {
  // expected-error@+1 {{cannot call method `abort` in type or `comptime`}}
  let x: (n: u64, where trap.abort() == 0) = 1;
  0
}

fun main() -> u64 { 0 }
