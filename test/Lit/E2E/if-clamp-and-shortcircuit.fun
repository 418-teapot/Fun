// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 64
// CHECK-NOT: {{.}}

fun pick(comptime T: Type, c: bool, a: T, b: T) -> T {
  if c { a } else { b }
}

fun clamp(x: u64, lo: u64, hi: u64) -> u64 {
  if x < lo {
    lo
  } else if x > hi {
    hi
  } else {
    x
  }
}

fun main(trap: Trap) -> u64 {
  let a: u64 = clamp(2, 5, 10);
  let b: u64 = clamp(15, 5, 10);
  let c: u64 = clamp(7, 5, 10);
  let five: u64 = 5;
  let max_u64: u64 = 18446744073709551615;
  let ok1: bool = (a == 5) && (b != 5) && (c <= 7) && (c >= 7);
  let ok2: bool =
    !(a > b) && !(b < a) && !(five <= 4) && !(4 >= five) && !!true;
  let ok3: bool = false && true || max_u64 > 0 && !(a == b);
  let flag: bool =
    pick(bool, true || (trap.abort() == a), true, false);
  let s1: u64 =
    if ok1 && ok2 && ok3 {
      pick(u64, true, 20, 99)
    } else {
      trap.abort()
    };
  let s2: u64 =
    if false && (trap.abort() == a) {
      99
    } else {
      pick(u64, false, 99, 15)
    };
  let s3: u64 = if flag { 7 } else { 99 };
  let sum1: u64 = wrapping_add(a, b);
  let sum2: u64 = wrapping_add(s2, s3);
  let sum3: u64 = wrapping_add(s1, sum2);
  wrapping_add(c, wrapping_add(sum1, sum3))
}
