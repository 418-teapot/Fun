// RUN: %fun --verify-diagnostics %s

fun main() -> u64 {
  // expected-error@+1 {{cannot infer integer type for literal}}
  if 1 == 2 { 1 } else { 0 }
}
