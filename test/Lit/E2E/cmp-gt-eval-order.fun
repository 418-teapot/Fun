// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.contractViolation
// CHECK-NOT: {{.}}

fun main(trap: Trap) -> u64 {
  let max_u64: u64 = 18446744073709551615;
  if trap.abort() > wrapping_add(max_u64, 1) {
    1
  } else {
    0
  }
}
