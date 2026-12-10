// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: integer literal 18446744073709551616}}
fun main() -> u64 { 18446744073709551616 }
