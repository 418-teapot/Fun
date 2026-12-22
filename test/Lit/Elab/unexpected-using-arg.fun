// RUN: %fun --verify-diagnostics %s

fun main(using trap: Trap) -> u64 {
  // expected-error@+1 {{elab error: unexpected `using` argument}}
  wrapping_add(1, 2, using trap)
}
