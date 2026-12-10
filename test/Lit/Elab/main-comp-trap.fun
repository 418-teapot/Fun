// RUN: %fun --dump-ir %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: (program (main 0)
// CHECK-NEXT:   (func 0 (arity 0) (/ (num 1) (num 0)))
// CHECK-NEXT: )
// CHECK-NOT: {{.}}

fun main() -> Comp(Trap, u64) { 1 / 0 }
