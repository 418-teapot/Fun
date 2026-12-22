// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 42
// CHECK-NOT: {{.}}

fun calc(a: u64, b: u64, using trap: Trap) -> u64 {
  wrapping_add(a, checked_div(b, 2))
}

fun main(using trap: Trap) -> u64 {
  let x: u64 = 10;
  let x: u64 = calc(x, 6);
  wrapping_add(x, 29)
}
