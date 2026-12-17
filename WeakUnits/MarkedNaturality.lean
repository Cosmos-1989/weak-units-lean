module
public import WeakUnits.MarkedFunctor

@[expose] public section

/-! # Transport of marked components and naturality in the target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
variable {W : Wide C} {P Q R : Space W} {B : Collapses C}

namespace Marking
variable (A : Marking B P) (F : Forms W)

theorem carry {S : Pre C} (g : Transform T S) (i : B.kind) {v : (T.obj (B.upper i)).obj n}
    (h : (T.act (B.arrow i)).saturation.has v) :
    (S.act (B.arrow i)).saturation.has ((g.val _).app v) := by
  obtain ⟨c,e⟩ := h
  obtain ⟨u,rfl⟩ := (T.obj _).quotient_onto n c
  refine ⟨(S.obj _).quotient.app ((g.val _).app u),?_⟩
  exact ((S.act (B.arrow i)).quotient_natural _).symm.trans
    ((congrArg (S.obj _).quotient.app (g.natural (B.arrow i) u).symm).trans
      (((g.val _).quotient_natural _).trans ((congrArg (g.val _).components
        (((T.act (B.arrow i)).quotient_natural _).trans e)).trans
          ((g.val _).quotient_natural _).symm)))

def post {S : Pre C} (g : Transform T S) : Map (A.valid T).toSimp (A.valid S).toSimp where
  app p := ⟨p.val.seq (arrow W g),fun i v k => carry g i (p.property i v k)⟩
  natural _ _ := rfl

theorem natural_target {S : Pre C} (g : Transform T S) :
    (g.out (A.realization F)).thenMap (A.select F S) = (A.select F T).thenMap (A.post g) := rfl

end Marking
end Positive
end WeakUnits.Theta
