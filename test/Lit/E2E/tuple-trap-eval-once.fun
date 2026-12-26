// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Trap.contractViolation
// CHECK-NOT: {{.}}

fun make_pair_trap(t: Trap, ok: bool) -> (x: u64, where x != 0, y: u64) {
  t.assert(ok);
  (2, 3)
}

fun main(trap: Trap) -> u64 {
  let (a, b) = make_pair_trap(trap, false);
  wrapping_add(10 / a, b)
}
