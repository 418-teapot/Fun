// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (fun check ((param x (var u64))) (var bool)
// CHECK-SAME: (if (|| (&& (! (== (var x) (num 0))) (< (var x) (num 10)))
// CHECK-SAME: (>= (var x) (num 20))) (bool true)
// CHECK-SAME: (if (<= (var x) (num 15)) (bool false) (bool true)))){{$}}
// CHECK-NEXT: {{^}}  (fun main () (var u64)
// CHECK-SAME: (- (- (+ (num 1) (% (/ (* (num 2) (num 3)) (num 4)) (num 5)))
// CHECK-SAME: (num 6)) (num 7))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun check(x: u64) -> bool {
  if !(x == 0) && x < 10 || x >= 20 {
    true
  } else if x <= 15 {
    false
  } else {
    true
  }
}

// header comment
fun main() -> u64 {
  // inline
  1 + 2 * 3 / 4 % 5 - 6 - 7
}
