// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{expected type in `Type`, got value of type `Cap`}}
type Bad = Trap
fun main() -> u64 { 0 }
