// RUN: %fun --verify-diagnostics %s

fun main(using trap: Trap) -> u64 {
  // expected-error@+1 {{capability type cannot be returned from `if`}}
  let t: if true { Trap } else { Trap } = trap;
  checked_add(1, 2, trap: t)
}
