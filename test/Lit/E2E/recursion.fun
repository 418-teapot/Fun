// RUN: %fun %s | %FileCheck --match-full-lines %s

// CHECK-NOT: {{.}}
// CHECK: Value.u64 44
// CHECK-NOT: {{.}}

#[decreases(hi - i)]
fun count_up(i: u64, hi: u64, acc: u64, where i <= hi) -> u64 {
  if i == hi {
    acc
  } else {
    count_up(i + 1, hi, wrapping_add(acc, i))
  }
}

#[decreases(n)]
fun fib(n: u64) -> u64 {
  if n <= 1 {
    n
  } else {
    wrapping_add(fib(n - 1), fib(n - 2))
  }
}

#[decreases(n)]
fun countdown_u8(n: u8) -> u8 {
  if n == 0 {
    3
  } else {
    countdown_u8(n - 1)
  }
}

#[decreases(n)]
fun rebind_self(n: u64) -> u64 {
  if n == 0 {
    0
  } else {
    let x: (r: u64, where r == rebind_self(n - 1)) = rebind_self(n - 1);
    let y = if n == 1 { x } else { x };
    wrapping_add(y, n)
  }
}

#[decreases(n)]
fun div_step(n: u64, k: u64, where k > 0) -> u64 {
  if n / k < 5 && 5 <= n {
    if div_step(n / k, k) == 0 {
      0
    } else {
      10 / div_step(n / k, k)
    }
  } else {
    1
  }
}

#[decreases(n)]
fun tuple_self(n: u64) -> u64 {
  if n == 0 {
    0
  } else {
    let t: (a: u64, b: u64, where a < n && tuple_self(a) == tuple_self(a)) =
      (n - 1, 1);
    let (x, _y) = t;
    wrapping_add(tuple_self(x), 1)
  }
}

#[decreases(b)]
fun gcd(a: u64, b: u64) -> u64 {
  if b == 0 {
    a
  } else {
    gcd(b, a % b)
  }
}

fun main() -> u64 {
  let a: u64 = count_up(1, 5, 0);
  let b: u64 = fib(6);
  let c: u64 = if countdown_u8(10) == 3 { 1 } else { 0 };
  let d: u64 = rebind_self(3);
  let e: u64 = div_step(10, 3);
  let f: u64 = tuple_self(3);
  let g: u64 = gcd(48, 18);
  let s1: u64 = wrapping_add(wrapping_add(a, b), c);
  let s2: u64 = wrapping_add(wrapping_add(d, e), wrapping_add(f, g));
  wrapping_add(s1, s2)
}
