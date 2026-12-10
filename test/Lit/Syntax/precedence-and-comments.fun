// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (fun main () (var u64)
// CHECK-SAME: (+ (+ (num 1) (/ (/ (num 2) (num 3)) (num 4))) (num 5))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

// header comment
fun main() -> u64 {
  // inline
  1 + 2 / 3 / 4 + 5
}
