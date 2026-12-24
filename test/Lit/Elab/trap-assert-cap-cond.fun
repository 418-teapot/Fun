// RUN: %fun --verify-diagnostics %s

fun cap_bool(trap: Trap) -> bool {
  trap.assert(true);
  true
}

fun main(trap: Trap) -> u64 {
  // expected-error@+1 {{assertion condition cannot use capabilities}}
  trap.assert(cap_bool(trap));
  0
}
