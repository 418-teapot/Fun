// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 42
// CHECK-NOT: {{.}}

type NonZero = (x: u64, where x != 0)
type EvenNonZero = (y: NonZero, where y % 2 == 0)
type Pair(comptime A: Type, comptime B: Type) = (A, B)
type PosRange(comptime lo: u64, comptime hi: u64, where lo <= hi) =
  (x: u64, where lo <= x, where x <= hi)

#[unfold]
fun id(comptime A: Type, x: A) -> A {
  x
}

fun make_pair(comptime A: Type, a: A, b: A) -> (A, A) {
  (a, b)
}

fun take_swapped(p: (x: u64, y: u64, where y != 0, where x != 0)) ->
    (NonZero, NonZero) {
  p
}

fun take_nz_pair(p: (NonZero, NonZero)) ->
    (x: u64, y: u64, where y != 0, where x != 0) {
  p
}

fun take_even_a(x: EvenNonZero) ->
    (z: u64, where z % 2 == 0, where z != 0) {
  x
}

fun take_even_b(x: (z: u64, where z % 2 == 0, where z != 0)) -> EvenNonZero {
  x
}

fun take_nz(x: NonZero) -> u64 {
  20 / x
}

fun dep_multi_where(x: (a: u64, where a != 0, where 10 / a > 1)) -> u64 {
  x
}

fun interleaved_params(
    comptime A: Type,
    where true,
    x: u64,
    where x != 0,
    y: A,
    where 10 / x > 0) -> u64 {
  20 / x
}

fun check_signed_tuple(p: (u8, s16)) -> (u8, s16) {
  p
}

fun main() -> NonZero {
  let e1: EvenNonZero = 2;
  let e2: EvenNonZero = take_even_b(take_even_a(e1));
  let n1: u64 = take_nz(e2);
  let r: PosRange(1, 10) = 5;
  let d: u64 = dep_multi_where(r);
  let iv: u64 = interleaved_params(bool, 2, true);
  let p1: Pair(NonZero, NonZero) = make_pair(NonZero, 2, 4);
  let p2: (x: u64, y: u64, where y != 0, where x != 0) =
    take_nz_pair(id((NonZero, NonZero), take_swapped(p1)));
  let _p3: (NonZero, NonZero) = take_swapped(p2);
  let _p4: ((u8, s16), bool) = (check_signed_tuple((10, -20)), true);
  let _p5: (u64, bool) = id((u64, bool), (1, true));
  let _p6: (x: u64, where x != 0) = id((x: u64, where x != 0), 7);
  let res: u64 = wrapping_add(wrapping_add(n1, d), wrapping_add(iv, 17));
  if res == 0 { 1 } else { res }
}
