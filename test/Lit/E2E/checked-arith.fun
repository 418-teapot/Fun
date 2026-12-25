// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.s8 42
// CHECK-NOT: {{.}}

fun inc_u8(x: u8, where x <= 254) -> u8 {
  x + 1
}

fun comm_add_u8(x: u8, where x <= 254) -> u8 {
  1 + x
}

fun add_u8(a: u8, b: u8, where a <= wrapping_sub(255, b)) -> u8 {
  a + b
}

fun comm_var_add_u8(a: u8, b: u8, where b <= wrapping_sub(255, a)) -> u8 {
  a + b
}

fun sub_u64(a: u64, b: u64, where b <= a) -> u64 {
  a - b
}

fun sub_from_max_u8(x: u8) -> u8 {
  255 - x
}

fun sub_from_const_u8(x: u8, where x <= 10) -> u8 {
  10 - x
}

fun mul_u8(a: u8, b: u8, where b == 0 || a <= 255 / b) -> u8 {
  a * b
}

fun inc_s8(x: s8, where x <= 126) -> s8 {
  x + 1
}

fun dec_s8(x: s8, where x >= -127) -> s8 {
  x - 1
}

fun neg_s8(x: s8, where x != -128) -> s8 {
  0 - x
}

fun add_s8(
  a: s8,
  b: s8,
  where if b >= 0 { a <= wrapping_sub(127, b) }
    else { a >= wrapping_sub(-128, b) },
) -> s8 {
  a + b
}

fun sub_s8(
  a: s8,
  b: s8,
  where if b >= 0 { a >= wrapping_add(-128, b) }
    else { a <= wrapping_add(127, b) },
) -> s8 {
  a - b
}

fun dbl_s8(x: s8, where x >= -64, where x <= 63) -> s8 {
  x * 2
}

fun dbl_rev_conj_s8(x: s8, where x <= 63 && x >= -64) -> s8 {
  x * 2
}

fun mul_neg1_s8(x: s8, where x != -128) -> s8 {
  x * -1
}

fun mul_neg2_s8(x: s8, where x >= -63 && x <= 64) -> s8 {
  x * -2
}

fun mul_s8(
  a: s8,
  b: s8,
  where b == 0 || (if b == -1 { a != -128 }
    else { wrapping_mul(a, b) / b == a }),
) -> s8 {
  a * b
}

fun rem_s8(a: s8, b: s8, where b != 0 && b != -1) -> s8 {
  a % b
}

fun main() -> s8 {
  let prec: u8 = 10 + 20 * 3 - 5 % 3;
  let a: u8 = inc_u8(10);
  let b: u8 = comm_add_u8(20);
  let c: u8 = add_u8(100, 50);
  let c2: u8 = comm_var_add_u8(40, 60);
  let d: u64 = sub_u64(100, 58);
  let d2: u8 = sub_from_max_u8(55);
  let d3: u8 = sub_from_const_u8(3);
  let e: u8 = mul_u8(12, 10);
  let f: s8 = inc_s8(126);
  let g: s8 = dec_s8(-127);
  let g2: s8 = neg_s8(-127);
  let s_add: s8 = add_s8(50, -70);
  let s_sub: s8 = sub_s8(-50, -70);
  let h: s8 = dbl_s8(-64);
  let h2: s8 = dbl_rev_conj_s8(63);
  let h3: s8 = mul_neg1_s8(127);
  let h4: s8 = mul_neg2_s8(64);
  let m: s8 = mul_s8(-10, -12);
  let r: s8 = rem_s8(-7, 2);
  let ws: u8 = wrapping_sub(0, 1);
  let wm: u8 = wrapping_mul(20, 20);
  let sub_neg: s8 = 10 - -1;
  let id_ok: s8 = (r + 0) - 0;
  let ok: bool =
    (prec == 68) && (a == 11) && (b == 21) && (c == 150) && (c2 == 100)
      && (d == 42) && (d2 == 200) && (d3 == 7) && (e == 120) && (f == 127)
      && (g == -128) && (g2 == 127) && (s_add == -20) && (s_sub == 20)
      && (h == -128) && (h2 == 126) && (h3 == -127) && (h4 == -128)
      && (m == 120) && (r == -1) && (ws == 255) && (wm == 144)
      && (sub_neg == 11) && (id_ok * 1 == -1);
  if ok { 42 } else { 0 }
}
