// RUN: %fun --verify-diagnostics %s

type NonZero = (x: u64, where x != 0)
fun main() -> u64 {
  // expected-error@+1 {{cannot use type `NonZero` as a runtime value}}
  NonZero
}
