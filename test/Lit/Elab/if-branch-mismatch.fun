// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{elab error: type mismatch: expected `u64`, got `bool`}}
  if true { 1 } else { false }
}
