// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 0
// CHECK-NOT: {{.}}

fun main() -> u64 { wrapping_add(18446744073709551615, 1) }
