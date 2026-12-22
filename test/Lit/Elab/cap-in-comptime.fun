// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{`comptime` parameter cannot have capability type}}
fun bad(comptime t: Trap) -> u64 { 0 }
fun main() -> u64 { 0 }
