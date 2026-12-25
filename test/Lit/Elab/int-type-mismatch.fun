// RUN: %fun --verify-diagnostics %s

fun main() -> u8 {
  let a: u8 = 1;
  let b: s8 = 1;
  // expected-error@+1 {{type mismatch: expected `u8`, got `s8`}}
  if a == b { 1 } else { 0 }
}
