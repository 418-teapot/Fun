// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.contractViolation
// CHECK-NOT: {{.}}

fun main(trap: Trap) -> u64 {
  let x: u64 = 1;
  trap.assert(x == 2);
  42
}
