// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{parse error: attribute must be followed by a newline}}
#[unfold] fun f() -> u64 { 1 }

fun main() -> u64 { f() }
