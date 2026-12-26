// RUN: %fun --dump-ir %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program (main 5){{$}}
// CHECK-NEXT: {{^}}  (func 0 (arity 2) (div_unchecked (var 1) (var 0))){{$}}
// CHECK-NEXT: {{^}}  (func 1 (arity 2) (wrapping_add (var 1) (var 0))){{$}}
// CHECK-NEXT: {{^}}  (func 2 (arity 1) (wrapping_sub (var 0) (int u64 1))){{$}}
// CHECK-NEXT: {{^}}  (func 3 (arity 1) (var 0)){{$}}
// CHECK-NEXT: {{^}}  (func 4 (arity 3) (div_unchecked (var 2)
// CHECK-SAME: (call 3 (var 0)))){{$}}
// CHECK-NEXT: {{^}}  (func 5 (arity 0) (let (call 2 (int u64 5))
// CHECK-SAME: (call 0 (call 1 (int u64 10) (int u64 20)) (var 0)))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun div_gt(a: u64, b: u64, where b > 0) -> u64 {
  a / b
}

fun add_bounded(a: u64, b: u64, where a <= 10, where b <= 20) -> u64 {
  a + b
}

fun pred_pos(n: u64, where n > 1) -> (r: u64, where r > 0 && r < n) {
  n - 1
}

fun id_opaque(x: u64) -> u64 {
  x
}

fun div_eq_congr(
  a: u64,
  x: u64,
  y: u64,
  where x == y,
  where id_opaque(x) != 0,
) -> u64 {
  a / id_opaque(y)
}

fun main() -> u64 {
  let p = pred_pos(5);
  div_gt(add_bounded(10, 20), p)
}
