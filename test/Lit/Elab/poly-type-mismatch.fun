// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: type mismatch}}
fun bad(comptime T: Type, x: T) -> u64 { x }
fun main() -> u64 { 0 }
