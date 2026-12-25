// RUN: %fun --dump-ir %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program (main 1){{$}}
// CHECK-NEXT: {{^}}  (func 0 (arity 2)
// CHECK-SAME: (let (if (ne (var 0) (int u64 0)) (unit)
// CHECK-SAME: (trap contract_violation))
// CHECK-SAME: (seq (var 0) (div_unchecked (var 2) (var 1))))){{$}}
// CHECK-NEXT: {{^}}  (func 1 (arity 0) (let (int u64 10) (let (int u64 2)
// CHECK-SAME: (let (if (ne (var 0) (int u64 0)) (unit)
// CHECK-SAME: (trap contract_violation))
// CHECK-SAME: (seq (var 0)
// CHECK-SAME: (wrapping_add (call 0 (var 2) (var 1)) (int u64 3))))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun div_val(t: Trap, a: u64, b: u64) -> u64 {
  t.assert(b != 0);
  a / b
}

fun main(trap: Trap) -> u64 {
  let x: u64 = 10;
  let alt: Trap = trap;
  let y: u64 = 2;
  alt.assert(y != 0);
  wrapping_add(div_val(alt, x, y), 3)
}
