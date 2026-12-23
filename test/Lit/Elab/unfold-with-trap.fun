// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: `#[unfold]` cannot be used on a function}}
#[unfold]
fun div_half(a: u64, trap: Trap) -> u64 {
  checked_div(a, 2, trap)
}

fun main(trap: Trap) -> u64 {
  div_half(10, trap)
}
