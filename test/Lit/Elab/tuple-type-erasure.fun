// RUN: %fun --dump-ir %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program (main 2){{$}}
// CHECK-NEXT: {{^}}  (func 0 (arity 0) (unit)){{$}}
// CHECK-NEXT: {{^}}  (func 1 (arity 2) (pair (var 1) (var 0))){{$}}
// CHECK-NEXT: {{^}}  (func 2 (arity 0)
// CHECK-SAME: (let (call 1 (int u64 2) (int u64 40))
// CHECK-SAME: (let (fst (var 0))
// CHECK-SAME: (let (snd (var 1))
// CHECK-SAME: (wrapping_add (var 1) (var 0)))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

type NonZero = (x: u64, where x != 0)

fun make_ordered(a: NonZero, b: u64) -> (NonZero, u64) {
  (a, b)
}

fun main() -> u64 {
  let (x, y) = make_ordered(2, 40);
  wrapping_add(x, y)
}
