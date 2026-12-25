// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: main return type must be an integer type}}
fun main() -> bool { true }
