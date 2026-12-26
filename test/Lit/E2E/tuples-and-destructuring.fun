// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 42
// CHECK-NOT: {{.}}

type NonZero = (x: u64, where x != 0)
type Point = (u64, u64)

fun fst(comptime A: Type, comptime B: Type, p: (A, B)) -> A {
  p.0
}

fun div_mod(n: u64, d: NonZero, t: Trap) -> (q: u64, r: u64, where r < d) {
  let q = n / d;
  let r = n % d;
  t.assert(r < d);
  (q, r)
}

fun make_ordered(
    a: u64, b: u64, where a <= b) -> (x: u64, y: u64, where x <= y) {
  (a, b)
}

fun take_nz_pair(p: (NonZero, NonZero)) -> u64 {
  wrapping_add(10 / p.0, 20 / p.1)
}

fun dep_tuple_proj(p: (x: u64, where x != 0, where 10 / x > 1, y: u64)) -> u64 {
  let x = p.0;
  let y = p.1;
  wrapping_add(20 / x, y)
}

fun make_trap_pair(t: Trap) -> (NonZero, u64) {
  t.assert(true);
  (2, 5)
}

fun take_outer_where(p: (pair: (u64, u64), where pair.0 <= pair.1)) -> u64 {
  p.1 - p.0
}

fun make_nz() -> NonZero {
  2
}

fun make_nz_trap(t: Trap) -> NonZero {
  t.assert(true);
  5
}

fun mk_ord_shifted(
    x: u64, y: u64, where wrapping_add(x, 0) <= y) ->
    (a: u64, b: u64, where a <= b) {
  (wrapping_add(x, 0), y)
}

fun mk_nested_unit(
    a: u64, where a != 0, where a > 1) ->
    (u: (u0: unit, where a != 0), where a > 1) {
  ()
}

fun proj_or_guarded(
    p: (x: u64, y: u64, where x == 0 || 10 / x > 1)) ->
    (z: u64, where z == 0 || 10 / z > 1) {
  p.0
}

fun main(trap: Trap) -> u64 {
  let entry: (Point, bool) = ((10, 3), true);
  let ((x, y), flag) = entry;
  let flat: (u64, u64, bool) = (x, y, flag);
  let sum1 = if flat.2 { wrapping_add(entry.0.0, flat.1) } else { 0 };
  let (q, r) = div_mod(17, 5, trap);
  let ordered = make_ordered(3, 8);
  let (lo, hi) = ordered;
  let diff = hi - lo;
  let nz_pair: (NonZero, NonZero) = (2, 5);
  let (a, b) = nz_pair;
  let p2 = (a, b);
  let s_nz = take_nz_pair(p2);
  let fst_nz: NonZero = fst(NonZero, u64, (5, 9));
  let s_dep = dep_tuple_proj((4, 2));
  let s_outer = take_outer_where((2, 4));
  let s_trap = make_trap_pair(trap).0;
  let nz_ten: NonZero = 10;
  let u: u64 = 3;
  let p_mix = (make_nz(), nz_ten);
  let p_diff = (wrapping_add(u, 0), nz_ten);
  let p_trap_mix = (make_nz(), make_nz_trap(trap));
  let ord_s = mk_ord_shifted(u, 12);
  let lit_proj = wrapping_add((u, nz_ten).0, (make_nz(), u).1);
  let dv: u64 = 4;
  mk_nested_unit(dv);
  let g = proj_or_guarded((2, 9));
  let base_sum = wrapping_add(
    wrapping_add(sum1, diff),
    wrapping_add(
      wrapping_add(s_nz, 20 / fst_nz),
      wrapping_add(wrapping_add(s_dep, s_outer), s_trap)
    )
  );
  let extra = wrapping_add(
    wrapping_add(p_mix.1, p_diff.0),
    wrapping_add(
      wrapping_add(p_trap_mix.1, ord_s.1),
      wrapping_add(lit_proj, wrapping_add(20 / dv, g))
    )
  );
  let _unused = wrapping_add(q, r);
  wrapping_sub(wrapping_add(base_sum, extra), 43)
}
