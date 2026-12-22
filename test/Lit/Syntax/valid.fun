// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (expose fun id ((comptime-param A (var Type))
// CHECK-SAME: (param x (var A))) (var A) (var x)){{$}}
// CHECK-NEXT: {{^}}  (fun helper ((param a (var u64))
// CHECK-SAME: (using-param trap (var Trap))) (var u64)
// CHECK-SAME: (let-using local_trap (var Trap) (var trap)
// CHECK-SAME: (call checked_div (var a) (num 2)
// CHECK-SAME: (using (var local_trap))))){{$}}
// CHECK-NEXT: {{^}}  (fun main ((using-param trap (var Trap))) (var u64)
// CHECK-SAME: (let a (var Bool) (bool true)
// CHECK-SAME: (let b (var Bool) (bool false)
// CHECK-SAME: (call helper (num 10) (using (var trap)))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

expose fun id(comptime A: Type, x: A,) -> A {
  x
}

fun helper(
  a: u64,
  using trap: Trap,
) -> u64 {
  let using local_trap: Trap = trap;
  checked_div(a, 2, using local_trap,)
}

fun main(using trap: Trap) -> u64 {
  let a: Bool = true;
  let b: Bool = false;
  helper(10, using trap)
}
