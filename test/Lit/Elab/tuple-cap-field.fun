// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{elab error: tuple field cannot have capability type}}
fun bad(p: (Trap, u64)) -> u64 { 0 }
fun main() -> u64 { 0 }
