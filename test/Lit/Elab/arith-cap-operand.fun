// RUN: %fun --verify-diagnostics %s

fun get_val(t: Trap) -> u8 {
  let x: u8 = 1;
  t.assert(x == 1);
  x
}

fun main(t: Trap) -> u8 {
  let y: u8 = 2;
  // expected-error@+1 {{cannot prove overflow contract for capability}}
  get_val(t) + y
}
