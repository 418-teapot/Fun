// RUN: %fun --verify-diagnostics %s

fun main() -> s8 {
  let x: s8 = 1;
  // expected-error@+1 {{unary '-' is only supported on integer literals}}
  -x
}
