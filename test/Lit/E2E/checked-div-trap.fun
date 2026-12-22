// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.divideByZero
// CHECK-NOT: {{.}}

fun main(using trap: Trap) -> u64 {
  wrapping_add(10, checked_div(2, 0))
}
