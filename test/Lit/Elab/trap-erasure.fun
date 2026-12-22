// RUN: %fun --dump-ir %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program (main 1){{$}}
// CHECK-NEXT: {{^}}  (func 0 (arity 2) (checked_div (var 1) (var 0))){{$}}
// CHECK-NEXT: {{^}}  (func 1 (arity 0) (let (num 10) (let (num 2)
// CHECK-SAME: (checked_add (call 0 (var 1) (var 0)) (num 3))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun div_val(a: u64, b: u64, using t: Trap) -> u64 {
  checked_div(a, b)
}

fun main(using trap: Trap) -> u64 {
  let x: u64 = 10;
  let alt: Trap = trap;
  let y: u64 = 2;
  checked_add(div_val(x, y, t: alt), 3, trap: alt)
}
