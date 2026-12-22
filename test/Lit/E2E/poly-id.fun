// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 42
// CHECK-NOT: {{.}}

expose fun id(comptime T: Type, x: T) -> T {
  x
}

fun main() -> u64 {
  wrapping_add(id(u64, 40), 2)
}
