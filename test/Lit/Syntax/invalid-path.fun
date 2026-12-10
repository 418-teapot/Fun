// RUN: %fun --verify-diagnostics %s

// expected-error@+1 {{parse error: unsupported path or associated function}}
fun main() -> u64 { Foo::new() }
