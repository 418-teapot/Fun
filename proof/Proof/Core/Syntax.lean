module

public import Fun.Core.Syntax

namespace Proof.Core

open Fun.Core

public theorem Mult.add_comm (a b : Mult) :
    Mult.add a b = Mult.add b a := by
  cases a <;> cases b <;> rfl

public theorem Mult.add_assoc (a b c : Mult) :
    Mult.add (Mult.add a b) c = Mult.add a (Mult.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

public theorem Mult.zero_add (a : Mult) :
    Mult.add .zero a = a := by
  cases a <;> rfl

public theorem Mult.add_zero (a : Mult) :
    Mult.add a .zero = a := by
  cases a <;> rfl

public theorem Mult.mul_comm (a b : Mult) :
    Mult.mul a b = Mult.mul b a := by
  cases a <;> cases b <;> rfl

public theorem Mult.mul_assoc (a b c : Mult) :
    Mult.mul (Mult.mul a b) c = Mult.mul a (Mult.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

public theorem Mult.one_mul (a : Mult) :
    Mult.mul .one a = a := by
  cases a <;> rfl

public theorem Mult.mul_one (a : Mult) :
    Mult.mul a .one = a := by
  cases a <;> rfl

public theorem Mult.zero_mul (a : Mult) :
    Mult.mul .zero a = .zero := by
  cases a <;> rfl

public theorem Mult.mul_zero (a : Mult) :
    Mult.mul a .zero = .zero := by
  cases a <;> rfl

public theorem Mult.left_distrib (a b c : Mult) :
    Mult.mul a (Mult.add b c) =
      Mult.add (Mult.mul a b) (Mult.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

public theorem Mult.right_distrib (a b c : Mult) :
    Mult.mul (Mult.add a b) c =
      Mult.add (Mult.mul a c) (Mult.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

end Proof.Core
