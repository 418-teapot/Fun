// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: parameter `T` is out of order}}
fun bad(x: u64, comptime T: Type) -> u64 { x }
fun main() -> u64 { 0 }
