// RUN: %fun --dump-ir %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program (main 2){{$}}
// CHECK-NEXT: {{^}}  (func 0 (arity 1) (if (eq (var 0) (int u64 0))
// CHECK-SAME: (int u64 0) (wrapping_add (var 0)
// CHECK-SAME: (call 0 (wrapping_sub (var 0) (int u64 1)))))){{$}}
// CHECK-NEXT: {{^}}  (func 1 (arity 2) (if (eq (var 0) (int u64 0))
// CHECK-SAME: (var 1) (call 1 (var 1)
// CHECK-SAME: (wrapping_sub (var 0) (int u64 1))))){{$}}
// CHECK-NEXT: {{^}}  (func 2 (arity 0) (wrapping_add
// CHECK-SAME: (call 0 (int u64 5)) (call 1 (int u64 3) (int u64 2)))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

#[decreases(n)]
fun sum_to(n: u64) -> u64 {
  if n == 0 {
    0
  } else {
    wrapping_add(n, sum_to(n - 1))
  }
}

#[decreases(n)]
fun repeat_id(comptime T: Type, x: T, n: u64) -> T {
  if n == 0 {
    x
  } else {
    repeat_id(T, x, n - 1)
  }
}

fun main() -> u64 {
  wrapping_add(sum_to(5), repeat_id(u64, 3, 2))
}
