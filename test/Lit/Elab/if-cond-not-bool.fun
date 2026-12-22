// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{elab error: type mismatch: expected `bool`, got `u64`}}
  if 1 { 2 } else { 3 }
}
