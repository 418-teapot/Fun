// RUN: %fun --dump-ir %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program (main 1){{$}}
// CHECK-NEXT: {{^}}  (func 0 (arity 2) (+ (var 1) (var 0))){{$}}
// CHECK-NEXT: {{^}}  (func 1 (arity 0) (let (num 10)
// CHECK-SAME: (let (+ (var 0) (num 18446744073709551615))
// CHECK-SAME: (call 0 (var 0) (num 2))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun sub_like(a: u64, b: u64) -> u64 { a + b }
fun main() -> u64 {
  let x: u64 = 10;
  let x: u64 = x + 18446744073709551615;
  sub_like(x, 2)
}
