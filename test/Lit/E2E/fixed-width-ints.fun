// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.s8 42
// CHECK-NOT: {{.}}

fun div_ne_neg1(a: s8, b: s8, where b != 0, where b != -1) -> s8 {
  a / b
}

fun div_ne_min(a: s8, b: s8, where b != 0, where a != -128) -> s8 {
  a / b
}

fun div_disj(a: s8, b: s8, where b != 0, where a != -128 || b != -1) -> s8 {
  a / b
}

fun div_comm_disj(a: s8, b: s8, where b != 0, where b != -1 || a != -128)
    -> s8 {
  a / b
}

fun div_conj(a: s8, b: s8, where b != 0 && b != -1) -> s8 {
  a / b
}

fun div_branch(a: s8, b: s8, where b != 0) -> s8 {
  if a == -128 { 0 } else { a / b }
}

fun main() -> s8 {
  let u8_max: u8 = 255;
  let u8_wrap: u8 = wrapping_add(u8_max, 1);
  let u16_val: u16 = 65535;
  let u32_val: u32 = 4294967295;
  let s16_min: s16 = -32768;
  let s32_min: s32 = -2147483648;
  let s64_min: s64 = -9223372036854775808;
  let x: s8 = -7;
  let q: s8 = x / 2;
  let r1: s8 = div_ne_neg1(x, 2);
  let r2: s8 = div_ne_min(-127, -1);
  let r3: s8 = div_disj(-128, 4);
  let r4: s8 = div_disj(-127, -1);
  let r5: s8 = div_comm_disj(-127, -1);
  let r6: s8 = div_conj(-128, 2);
  let r7: s8 = div_branch(-127, -1);
  let ok: bool =
    (u8_wrap == 0) && (u16_val > 0) && (u32_val > 0)
      && (s16_min < 0) && (s32_min < 0) && (s64_min < 0)
      && (q == -3) && (0 > x) && (wrapping_add(1, x) == -6)
      && (r1 == -3) && (r2 == 127) && (r3 == -32)
      && (r4 == 127) && (r5 == 127) && (r6 == -64) && (r7 == 127);
  if ok { 42 } else { 0 }
}
