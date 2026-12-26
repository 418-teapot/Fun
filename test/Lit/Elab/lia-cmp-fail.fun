// RUN: %fun --verify-diagnostics %s

fun need_lt(a: u64, b: u64, where a < b) -> u64 {
  b - a
}

fun le_not_lt(a: u64, b: u64, where a <= b) -> u64 {
  // expected-error@+1 {{cannot prove contract `(lt a b)`}}
  need_lt(a, b)
}

fun main() -> u64 {
  0
}
