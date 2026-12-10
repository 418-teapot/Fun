// RUN: %fun --dump-ast %s | %FileCheck %s

// CHECK-NOT: {{.}}
// CHECK: {{^}}(program{{$}}
// CHECK-NEXT: {{^}}  (fun id ((param A (var AnyType)) (param x (var A)))
// CHECK-SAME: (var A) (var x)){{$}}
// CHECK-NEXT: {{^}}  (fun consume_token ((param t (var Token)))
// CHECK-SAME: (call Comp (var Trap) (var u64)) (call consume (var t))){{$}}
// CHECK-NEXT: {{^}}  (fun main ((param u64 (var u64)) (param Token (var Token))
// CHECK-SAME: (param AnyType (var AnyType))) (var main)
// CHECK-SAME: (let a (var Bool) (bool true)
// CHECK-SAME: (let b (var Bool) (bool false)
// CHECK-SAME: (let r (var Token) (call id (var Token) (token-new))
// CHECK-SAME: (let u64 (var Token) (call consume_token (var r))
// CHECK-SAME: (let Token (var AnyType) (call consume (token-new))
// CHECK-SAME: (let AnyType (var main) (var main)
// CHECK-SAME: (+ (+ (+ (+ (call id (var u64) (num 40)) (var u64)) (var Token))
// CHECK-SAME: (var AnyType)) (num 2))))))))){{$}}
// CHECK-NEXT: {{^}}){{$}}
// CHECK-NOT: {{.}}

fun id(A: AnyType, x: A) -> A {
  x
}

fun consume_token(t: Token) -> Comp(Trap, u64) {
  consume(t)
}

fun main(u64: u64, Token: Token, AnyType: AnyType) -> main {
  let a: Bool = true;
  let b: Bool = false;
  let r: Token = id(Token, Token::new());
  let u64: Token = consume_token(r);
  let Token: AnyType = consume(Token::new());
  let AnyType: main = main;
  id(u64, 40) + u64 + Token + AnyType + 2
}
