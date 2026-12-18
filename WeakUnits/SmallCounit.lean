module
public import WeakUnits.SmallInjectivity

@[expose] public section

/-! # The rectangular counit is an isomorphism in degrees zero and one -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

include O
theorem lift_at (l : b ≤ 1) (q : ((extended R).obj (block b t)).obj n)
    (p : Hom (block a s) (block b t)) (h : Increasing p.outer) (u : Arrow m n) :
    atShape q p h u = (low O l p h).app
      ((R.obj (b,t)).act u (((ε R).val (b,t)).app q)) := by
  have e : a ≤ b := Runs.size h
  cases a with
  | zero =>
    let g := uniform p.outer (C.unit t)
    have x := vertex_at O q p h u
    have y := (vertex_at O q g h u).symm.trans (at_unit q p.outer h (C.unit t) u)
    exact x.trans ((turn_zero O s t C.pt _).symm.trans (congrArg (rotate O s t).app y))
  | succ a =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    obtain ⟨g,rfl⟩ : ∃ g, p = uniform (Arrow.ident 1) g := ⟨_,determined p h⟩
    exact (at_unit q (Arrow.ident _) h g u).trans (on_uniform O _ _ h g _).symm

def small (l : b ≤ 1) (t : C.Obj) :
    SimpIso ((extended R).obj (block b t)) (R.obj (b,t)) where
  to := (ε R).val (b,t)
  inv := extendLow O t l
  left := by
    intro n q
    apply Mor.ext
    rintro ⟨a,s⟩ m ⟨⟨⟨⟩,p,h⟩,u⟩
    exact (lift_at O l q (a := a) (s := s) p h.1 u).symm
  right z := by
    have e : ∀ (p q : Hom (block b t) (block b t)) h k, p = q →
        (low O l p h).app ((R.obj (b,t)).act (Arrow.ident _) z) =
          (low O l q k).app ((R.obj (b,t)).act (Arrow.ident _) z) :=
      fun _ _ _ _ w => by cases w; rfl
    refine (e _ _ (Increasing.ident _) (Increasing.ident _) (block_unit b t).symm).trans ?_
    exact (on_uniform O _ _ _ _ _).trans ((R.ident _).trans ((R.obj _).ident z))

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
