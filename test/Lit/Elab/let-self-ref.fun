// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  let x: u64 = x; // expected-error {{elab error: undefined variable `x`}}
  x
}
