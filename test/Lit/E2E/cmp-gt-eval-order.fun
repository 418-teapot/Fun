// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.divideByZero
// CHECK-NOT: {{.}}

fun main(using trap: Trap) -> u64 {
  if checked_div(1, 0) > checked_add(18446744073709551615, 1) {
    1
  } else {
    0
  }
}
