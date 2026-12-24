// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 42
// CHECK-NOT: {{.}}

fun calc(a: u64, b: u64) -> u64 {
  wrapping_add(a, b / 2)
}

fun main() -> u64 {
  let x: u64 = 10;
  let x: u64 = calc(x, 6);
  wrapping_add(x, 29)
}
