// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 77
// CHECK-NOT: {{.}}

fun f(x: u64) -> u64 {
  wrapping_add(x, 1)
}

fun g(x: u64, y: u64) -> u64 {
  wrapping_add(x, y)
}

fun need_eq(a: u64, b: u64, where a == b) -> u64 {
  a
}

fun need_le10(v: u64, where v <= 10) -> u64 {
  v
}

fun need_le20(v: u64, where v <= 20) -> u64 {
  v
}

fun div_fx_fy(a: u64, x: u64, y: u64, where x == y, where f(x) != 0) -> u64 {
  a / f(y)
}

fun div_fy_fx(a: u64, x: u64, y: u64, where x == y, where f(y) != 0) -> u64 {
  a / f(x)
}

fun eq_fx_fy(x: u64, y: u64, where x == y) -> u64 {
  need_eq(f(x), f(y))
}

fun eq_g_2arg(
  x: u64,
  y: u64,
  z: u64,
  w: u64,
  where x == y,
  where z == w,
) -> u64 {
  need_eq(g(x, z), g(y, w))
}

fun trans_div(
  a: u64,
  x: u64,
  y: u64,
  z: u64,
  where x == y,
  where y == z,
  where f(x) != 0,
) -> u64 {
  a / f(z)
}

fun const_canon_xy(
  a: u64,
  x: u64,
  y: u64,
  where x == 5,
  where y == 5,
  where f(x) != 0,
) -> u64 {
  a / f(y)
}

fun const_canon_5x(
  a: u64,
  x: u64,
  where x == 5,
  where f(5) != 0,
) -> u64 {
  a / f(x)
}

fun mul_wrap_lia(
  x: u64,
  y: u64,
  z: u64,
  where x == y,
  where wrapping_mul(x, z) <= 10,
) -> u64 {
  need_le20(wrapping_mul(y, z))
}

fun mul_checked_lia(
  x: u64,
  y: u64,
  where x == y,
  where x <= 10,
  where x * 2 <= 10,
) -> u64 {
  need_le10(y * 2)
}

fun if_branch_congr(a: u64, x: u64, y: u64) -> u64 {
  let r1: u64 = if x == y { need_eq(f(x), f(y)) } else { 0 };
  let r2: u64 = if x == y && f(x) != 0 { a / f(y) } else { 0 };
  wrapping_add(r1, r2)
}

fun where_div_congr(
  x: u64,
  y: u64,
  where x == y,
  where f(x) != 0,
  where 10 / f(y) > 0,
) -> u64 {
  10 / f(y)
}

fun call_where_div_congr(
  a: u64,
  b: u64,
  where a == b,
  where f(a) != 0,
  where 10 / f(b) > 1,
) -> u64 {
  where_div_congr(a, b)
}

fun not_ne_congr(x: u64, y: u64, where !(x != y)) -> u64 {
  need_eq(f(x), f(y))
}

fun hyp_div_repair_rev(
  a: u64,
  b: u64,
  x: u64,
  where x > 0,
  where a == b,
  where b / x > 0,
) -> (r: u64, where r > 0) {
  a / x
}

fun multi_hyp_shift_and_mixed_width(
  a: u64,
  b: u64,
  p: u8,
  q: u8,
  where a == b,
  where p == q,
  where f(b) >= 2,
  where f(b) <= 10,
) -> (r: u64, where r >= 2, where r <= 20) {
  let _u: u8 = if q == p { p } else { q };
  f(a)
}

fun s64_f(x: s64) -> s64 {
  wrapping_add(x, 1)
}

fun s64_div_congr(
  a: s64,
  x: s64,
  y: s64,
  where x == y,
  where s64_f(x) > 0,
) -> s64 {
  a / s64_f(y)
}

fun main() -> u64 {
  let r_div: u64 =
    if f(2) != 0 && f(5) != 0 {
      let r1: u64 = div_fx_fy(12, 2, 2);
      let r2: u64 = div_fy_fx(15, 2, 2);
      let r5: u64 = trans_div(18, 2, 2, 2);
      let r6: u64 = const_canon_xy(24, 5, 5);
      let r7: u64 = const_canon_5x(30, 5);
      let s_a: u64 = wrapping_add(wrapping_add(r1, r2), r5);
      wrapping_add(s_a, wrapping_add(r6, r7))
    } else {
      0
    };
  let r3: u64 = eq_fx_fy(2, 2);
  let r4: u64 = eq_g_2arg(1, 1, 2, 2);
  let r8: u64 = mul_wrap_lia(2, 2, 3);
  let r9: u64 = mul_checked_lia(4, 4);
  let r10: u64 = if_branch_congr(12, 2, 2);
  let a: u64 = g(1, 0);
  let b: u64 = g(0, 1);
  let r11: u64 =
    if a == b && f(a) != 0 {
      if 10 / f(b) > 1 {
        call_where_div_congr(a, b)
      } else {
        0
      }
    } else {
      0
    };
  let r12: u64 = not_ne_congr(2, 2);
  let r13: u64 = hyp_div_repair_rev(10, 10, 2);
  let r14: u64 =
    if f(2) >= 2 && f(2) <= 10 {
      multi_hyp_shift_and_mixed_width(2, 2, 1, 1)
    } else {
      0
    };
  let r15: u64 =
    if s64_f(2) > 0 {
      if s64_div_congr(30, 2, 2) == 10 { 10 } else { 0 }
    } else {
      0
    };
  let s1: u64 = wrapping_add(r_div, wrapping_add(r3, r4));
  let s2: u64 = wrapping_add(wrapping_add(r8, r9), r10);
  let s3: u64 = wrapping_add(wrapping_add(r11, r12), wrapping_add(r13, r14));
  wrapping_add(wrapping_add(s1, s2), wrapping_add(s3, r15))
}
