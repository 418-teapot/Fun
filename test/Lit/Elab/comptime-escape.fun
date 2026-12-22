// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{cannot use `comptime` variable `n` in runtime}}
fun bad(comptime n: u64) -> u64 { n }
fun main() -> u64 { 0 }
