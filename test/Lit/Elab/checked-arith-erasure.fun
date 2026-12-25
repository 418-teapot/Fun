// RUN: %fun --dump-ir %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: (program (main 3)
// CHECK-NEXT:   (func 0 (arity 1) (wrapping_add (var 0) (int u8 1)))
// CHECK-NEXT:   (func 1 (arity 2) (wrapping_sub (var 1) (var 0)))
// CHECK-NEXT:   (func 2 (arity 1) (wrapping_mul (var 0) (int s8 2)))
// CHECK-NEXT:   (func 3 (arity 0) (call 2 (int s8 10)))
// CHECK-NEXT: )
// CHECK-NOT: {{.}}

fun inc_u8(x: u8, where x <= 254) -> u8 {
  x + 1
}

fun sub_u8(a: u8, b: u8, where b <= a) -> u8 {
  a - b
}

fun dbl_s8(x: s8, where x >= -64, where x <= 63) -> s8 {
  x * 2
}

fun main() -> s8 {
  dbl_s8(10)
}
