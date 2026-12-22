// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: main return type must be `u64`}}
fun main() -> bool { true }
