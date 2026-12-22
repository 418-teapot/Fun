// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: `comptime` parameters are not enabled}}
fun id(comptime T: Type, x: u64) -> u64 { x }
fun main() -> u64 { 0 }
