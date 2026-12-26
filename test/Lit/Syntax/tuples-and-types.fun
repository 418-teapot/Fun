// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (type NonZero ()
// CHECK-SAME: (refine x (var u64) (!= (var x) (num 0)))){{$}}
// CHECK-NEXT: {{^}}  (type Bounded ((comptime-param hi (var u64)))
// CHECK-SAME: (refine x (var u64) (< (var x) (var hi)))){{$}}
// CHECK-NEXT: {{^}}  (type PosRange ((comptime-param lo (var u64))
// CHECK-SAME: (comptime-param hi (var u64)) (where (<= (var lo) (var hi))))
// CHECK-SAME: (refine x (var u64) (<= (var lo) (var x))
// CHECK-SAME: (<= (var x) (var hi)))){{$}}
// CHECK-NEXT: {{^}}  (type OrderedPair () (tuple (field x (var u64))
// CHECK-SAME: (where (!= (var x) (num 0))) (field y (var u64))
// CHECK-SAME: (where (< (var x) (var y))))){{$}}
// CHECK-NEXT: {{^}}  (fun f ((param x (var u64)) (where (!= (var x) (num 0)))
// CHECK-SAME: (param y (var u64))) (tuple (field (var u64)) (field (var u64)))
// CHECK-SAME: (tuple (var x) (var y))){{$}}
// CHECK-NEXT: {{^}}  (fun main () (var u64)
// CHECK-SAME: (let (tuple (tuple x y) flag)
// CHECK-SAME: (tuple (tuple (num 1) (num 2)) (bool true))
// CHECK-SAME: (let p (tuple (num 3) (num 4))
// CHECK-SAME: (+ (var x) (proj (proj (tuple (var p) (var flag)) 0) 1))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

type NonZero = (x: u64, where x != 0)
type Bounded(comptime hi: u64) = (x: u64, where x < hi)
type PosRange(comptime lo: u64, comptime hi: u64, where lo <= hi) =
  (x: u64, where lo <= x, where x <= hi)
type OrderedPair = (x: u64, where x != 0, y: u64, where x < y)

fun f(x: u64, where x != 0, y: u64) -> (u64, u64) {
  (x, y)
}

fun main() -> u64 {
  let ((x, y), flag) = ((1, 2), true);
  let p = (3, 4);
  x + (p, flag).0.1
}
