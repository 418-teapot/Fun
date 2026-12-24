// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 69
// CHECK-NOT: {{.}}

fun noop() -> unit {
  ()
}

fun divide(a: u64, b: u64, where b != 0) -> u64 {
  a / b
}

fun divide_or_zero(a: u64, b: u64) -> u64 {
  if b == 0 { 0 } else { a / b }
}

fun divide_or_zero_neg(a: u64, b: u64) -> u64 {
  if !(b == 0) { a / b } else { 0 }
}

fun divide_or_abort(a: u64, b: u64, trap: Trap) -> u64 {
  trap.assert(b != 0);
  a / b
}

fun divide_or_die(a: u64, b: u64, trap: Trap) -> u64 {
  if b == 0 { trap.abort() } else { a / b }
}

fun make_nz(x: u64) -> (r: u64, where r != 0) {
  if x == 0 { 1 } else { x }
}

fun use_proj(a: u64, x: u64) -> u64 {
  let nz: (r: u64, where r != 0) = make_nz(x);
  a / nz.0
}

fun use_unpack(x: u64) -> u64 {
  make_nz(x)
}

fun main(trap: Trap) -> u64 {
  noop();
  let s1: u64 = wrapping_add(divide(20, 4), divide_or_zero(12, 3));
  let s2: u64 = wrapping_add(divide_or_zero(12, 0), divide_or_zero_neg(16, 2));
  let s3: u64 = wrapping_add(divide_or_abort(12, 3, trap),
    divide_or_die(14, 2, trap));
  let s4: u64 = wrapping_add(use_proj(20, 0), use_proj(20, 4));
  let s5: u64 = wrapping_add(use_unpack(0), use_unpack(10));
  let s6: u64 = if false { trap.abort() } else { 5 };
  wrapping_add(
    wrapping_add(wrapping_add(s1, s2), wrapping_add(s3, s4)),
    wrapping_add(s5, s6)
  )
}
