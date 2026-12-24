// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.contractViolation
// CHECK-NOT: {{.}}

fun main(trap: Trap) -> u64 {
  if trap.abort() > wrapping_add(18446744073709551615, 1) {
    1
  } else {
    0
  }
}
