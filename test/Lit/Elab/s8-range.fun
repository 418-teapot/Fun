// RUN: %fun --verify-diagnostics %s

fun main() -> s8 {
  // expected-error@+1 {{integer literal -129 out of range for s8}}
  -129
}
