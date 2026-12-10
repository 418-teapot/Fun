// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.divideByZero
// CHECK-NOT: {{.}}

fun main() -> Comp(Trap, u64) { 10 + 2 / 0 }
