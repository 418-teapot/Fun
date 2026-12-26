// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 162
// CHECK-NOT: {{.}}

fun div_pos(a: u64, x: u64, where x > 0) -> u64 {
  a / x
}

fun need_lt(a: u64, b: u64, where a < b) -> u64 {
  b - a
}

fun trans_lt(a: u64, b: u64, c: u64, where a < b && b <= c) -> u64 {
  need_lt(a, c)
}

fun need_eq(a: u64, b: u64, where a == b) -> u64 {
  a
}

fun antisym_eq(a: u64, b: u64, where a <= b && b <= a) -> u64 {
  need_eq(a, b)
}

fun need_le(a: u64, b: u64, where a <= b) -> u64 {
  b - a
}

fun not_lt_implies_le(a: u64, b: u64, where !(a < b)) -> u64 {
  need_le(b, a)
}

fun eq_ne_congr(a: u64, x: u64, y: u64, where x == y && y != 0) -> u64 {
  a / x
}

fun need_u64_nonneg(x: u64, where x >= 0) -> u64 { x }

fun need_u8_le255(x: u8, where x <= 255) -> u8 { x }

fun tautologies(x: u64, y: u8) -> u64 {
  let a: u64 = need_u64_nonneg(x);
  let b: u8 = need_u8_le255(y);
  let c: u64 = need_eq(x, x);
  wrapping_add(a, c)
}

fun add_u64_bounds(a: u64, b: u64, where a <= 10, where b <= 20) -> u64 {
  a + b
}

fun sub_u64_bounds(a: u64, b: u64, where b <= 10, where a >= 15) -> u64 {
  a - b
}

fun add_sub_s64_bounds(
  a: s64,
  b: s64,
  where a >= -10,
  where a <= 10,
  where b >= -20,
  where b <= 20,
) -> s64 {
  let s: s64 = a + b;
  let d: s64 = a - b;
  wrapping_add(s, d)
}

fun sub_one_lt(n: u64, where n > 0) -> u64 {
  need_lt(n - 1, n)
}

fun add_one_le(i: u64, len: u64, where i < len) -> u64 {
  need_le(i + 1, len)
}

fun mul_const_u8(x: u8, where x <= 100) -> u8 {
  x * 2
}

fun need_ge_one_s64(b: s64, where b >= 1) -> s64 {
  b
}

fun ne_split_s64(b: s64, where b >= 0, where b != 0) -> s64 {
  need_ge_one_s64(b)
}

fun dead_branch(a: u64, b: u64) -> u64 {
  if a < b && b < a {
    a / 0
  } else {
    7
  }
}

fun need_sum_bound(
  a: u64,
  b: u64,
  where a <= 50,
  where b <= 50,
  where a + b <= 100,
) -> u64 {
  a + b
}

fun use_sum_bound(x: u64, y: u64, where x <= 30, where y <= 40) -> u64 {
  need_sum_bound(x, y)
}

fun need_or_split(x: s64, where x < 0 || x >= 0) -> s64 {
  x
}

fun need_and_split(a: u64, b: u64, where a >= 1 && b >= 1) -> u64 {
  wrapping_add(a - 1, b - 1)
}

fun structural_cases(a: u64, b: u64, s: s64, where a >= 2 && b >= 2) -> u64 {
  let x: s64 = need_or_split(s);
  need_and_split(a, b)
}

fun signed_div_pos(a: s64, b: s64, where b > 0) -> s64 {
  a / b
}

fun need_and_path(a: u64, b: u64, where b != 0 && a / b >= 0) -> u64 {
  a / b
}

fun use_and_path(a: u64, b: u64, where b > 0) -> u64 {
  need_and_path(a, b)
}

fun need_if_goal(
  x: s64,
  where x >= -5,
  where x <= 5,
  where if x >= 0 { x <= 10 } else { x >= -10 },
) -> s64 {
  x
}

fun use_if_and_prop_and(a: u64, b: u64, where a >= 2, where b >= 3)
  -> (x: u64, where x > 0, where x >= 2) {
  let _s: s64 = need_if_goal(3);
  a
}

fun proj_lia_clause(
  p: (b: u64, c: u64, where c == 1, where b > 0, where 10 / b > 0),
) -> (x: u64, where x > 0, where 10 / x > 0) {
  p.0
}

fun need_div_gt(b: u64, where b > 0, where 10 / b > 0) -> u64 {
  b
}

fun call_div_gt_lia(x: u64, where x > 0, where 10 / x > 1) -> u64 {
  need_div_gt(x)
}

fun rem_bound(a: u64, b: u64, where b > 0) -> (r: u64, where r < b) {
  a % b
}

fun rem_const_plus_one(a: u64) -> (r: u64, where r <= 5) {
  (a % 5) + 1
}

fun rem_compound(a: u64, b: u64, where b < 100) -> (r: u64, where r <= b) {
  a % (b + 1)
}

fun main() -> u64 {
  let r1: u64 = div_pos(10, 2);
  let r2: u64 = trans_lt(1, 2, 5);
  let r3: u64 = antisym_eq(3, 3);
  let r4: u64 = not_lt_implies_le(4, 2);
  let r5: u64 = eq_ne_congr(8, 4, 4);
  let r6: u64 = tautologies(0, 1);
  let r7: u64 = add_u64_bounds(5, 10);
  let r8: u64 = sub_u64_bounds(20, 5);
  let r9: u64 = sub_one_lt(5);
  let r10: u64 = add_one_le(3, 10);
  let r11: u64 = dead_branch(1, 2);
  let r12: u64 = use_sum_bound(30, 40);
  let r13: u64 = structural_cases(5, 6, 1);
  let r14: u64 = use_if_and_prop_and(4, 5);
  let r15: u64 = proj_lia_clause((5, 1));
  let r16: u64 = call_div_gt_lia(5);
  let r17: u64 = wrapping_add(
    wrapping_add(rem_bound(17, 5).0, rem_const_plus_one(17).0),
    rem_compound(17, 4).0,
  );
  let s1: s64 = add_sub_s64_bounds(10, -5);
  let s2: s64 = ne_split_s64(3);
  let s3: s64 = signed_div_pos(20, 4);
  let m1: u8 = mul_const_u8(50);
  let d1: u64 = use_and_path(12, 3);
  let chk: u64 =
    if s1 == 20 && s2 == 3 && s3 == 5 && m1 == 100 && d1 == 4 { 2 } else { 0 };
  let u_sum1: u64 = wrapping_add(wrapping_add(r1, r2), wrapping_add(r3, r4));
  let u_sum2: u64 = wrapping_add(wrapping_add(r5, r6), wrapping_add(r7, r8));
  let u_sum3: u64 = wrapping_add(wrapping_add(r9, r10), wrapping_add(r11, r12));
  let u_sum4: u64 = wrapping_add(
    wrapping_add(r13, r14),
    wrapping_add(wrapping_add(r15, r16), wrapping_add(r17, chk)),
  );
  wrapping_add(wrapping_add(u_sum1, u_sum2), wrapping_add(u_sum3, u_sum4))
}
