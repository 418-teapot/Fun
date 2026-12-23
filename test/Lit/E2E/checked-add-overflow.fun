// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.overflow
// CHECK-NOT: {{.}}

fun main(trap: Trap) -> u64 {
  checked_add(18446744073709551615, 1, trap)
}
