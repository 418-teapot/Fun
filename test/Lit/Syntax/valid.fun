// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (attr (unfold) (fun id ((comptime-param A (var Type))
// CHECK-SAME: (param x (var A))) (var A) (var x))){{$}}
// CHECK-NEXT: {{^}}  (fun helper ((param a (var u64))
// CHECK-SAME: (using-param t (var Trap))) (var u64)
// CHECK-SAME: (let local_trap (var Trap) (var t)
// CHECK-SAME: (call checked_div (var a) (num 2)
// CHECK-SAME: (named trap (var local_trap))))){{$}}
// CHECK-NEXT: {{^}}  (fun main ((using-param trap (var Trap))) (var u64)
// CHECK-SAME: (let a (var bool) (bool true)
// CHECK-SAME: (let b (var bool) (bool false)
// CHECK-SAME: (call helper (num 10) (named t (var trap)))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

#[unfold,]
fun id(comptime A: Type, x: A,) -> A {
  x
}

fun helper(
  a: u64,
  using t: Trap,
) -> u64 {
  let local_trap: Trap = t;
  checked_div(a, 2, trap: local_trap,)
}

fun main(using trap: Trap) -> u64 {
  let a: bool = true;
  let b: bool = false;
  helper(10, t: trap)
}
