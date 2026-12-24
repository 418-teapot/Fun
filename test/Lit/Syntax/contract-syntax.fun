// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (fun nz ((param x (var u64)) (where (!= (var x) (num 0))))
// CHECK-SAME: (refine r (var u64) (!= (var r) (num 0))) (var x)){{$}}
// CHECK-NEXT: {{^}}  (fun cu ((param t (var Trap)) (param b (var bool)))
// CHECK-SAME: (refine (var unit) (bool true))
// CHECK-SAME: (seq (mcall (var t) assert (var b)) ())){{$}}
// CHECK-NEXT: {{^}}  (fun main () (var u64)
// CHECK-SAME: (proj (call nz (num 5)) 0)){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun nz(x: u64, where x != 0) -> (r: u64, where r != 0) {
  x
}

fun cu(t: Trap, b: bool) -> (unit, where true) {
  t.assert(b);
  ()
}

fun main() -> u64 {
  nz(5).0
}
