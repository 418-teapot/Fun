// RUN: %fun --verify-diagnostics %s

fun main(using trap: Trap) -> u64 {
  let using trap2: Trap = trap;
  // expected-error@+1 {{elab error: ambiguous implicit `Trap` capability}}
  checked_add(1, 2)
}
