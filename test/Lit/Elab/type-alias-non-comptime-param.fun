// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: type alias parameter `x` must be `comptime`}}
type Bad(x: u64) = u64
fun main() -> u64 { 0 }
