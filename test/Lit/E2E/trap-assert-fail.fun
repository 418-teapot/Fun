// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.contractViolation
// CHECK-NOT: {{.}}

fun main(trap: Trap) -> u64 {
  trap.assert(1 == 2);
  42
}
