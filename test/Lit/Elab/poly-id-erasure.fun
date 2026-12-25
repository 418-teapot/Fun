// RUN: %fun --dump-ir %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: (program (main 1)
// CHECK-NEXT:   (func 0 (arity 1) (var 0))
// CHECK-NEXT:   (func 1 (arity 0) (call 0 (int u64 40)))
// CHECK-NEXT: )
// CHECK-NOT: {{.}}

#[unfold]
fun id(comptime T: Type, x: T) -> T {
  x
}

fun main() -> u64 {
  id(u64, 40)
}
