module
public import WeakUnits.DiagonalCells

@[expose] public section

/-! # A relative latching criterion for the equivalence from row zero to the diagonal -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

open Pasting.Skeleta (sk boundary attachBoundary)

namespace Double
variable (B : Double C)

def first : Transform (B.layer 0) (B.part 1) where
  val x :=
    { app := fun {n} t => ⟨(B.row x n).constant t n,⟨0,Nat.zero_lt_succ _,Arrow.drop _,t,rfl⟩⟩
      natural := fun {_ n} u t => Subtype.ext (((B.vert u).natural (Arrow.drop _) t).symm.trans
        (congrArg (B.vert u).app ((B.row x n).constant_natural t u).symm)) }
  natural f t := Subtype.ext ((B.hor f).natural (Arrow.drop _) t).symm

def includeZero := B.first.thenMap (B.tower.inc 0)

theorem first_equiv (x : C.Obj) : HEquiv (B.first.val x) := by
  apply HEquiv.of_trivial
  apply Pasting.TrivialFibration.of_bijective
  · intro n t v e
    have l (p : (B.row x n).obj 0) :
        (B.row x n).act (Arrow.pick 0) ((B.row x n).constant p n) = p :=
      ((B.row x n).constant_natural _ _).trans ((B.row x n).constant_zero _)
    have h := congrArg Subtype.val e
    exact (l t).symm.trans ((congrArg ((B.row x n).act (Arrow.pick 0)) h).trans (l v))
  intro n v
  obtain ⟨k,h,u,t,w⟩ := v.property
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  have z : Arrow.drop n = u := Arrow.ext fun i h => (Nat.eq_zero_of_le_zero (u.bound i h)).symm
  exact ⟨t,Subtype.ext ((congrArg (fun f => (B.row x n).act f t) z).trans w)⟩

theorem include_equiv (k : InjectiveFibrant T)
    (h : ∀ i, HEquiv ((B.latch (i+1)).into T)) :
    HEquiv (B.includeZero.into T) := by
  have h₁ (i) : TrivialFibration ((B.latch (i+1)).into T) :=
    (Pasting.KanFibration.trivial_iff (Entire.kan (f := B.latch (i+1))
      (B.latching _).monic k)).mpr (h i)
  have h₂ : TrivialFibration ((B.tower.inc 0).into T) :=
    B.tower.enriched (fun n => B.next (n+1) k (h₁ n))
  exact (HEquiv.of_trivial h₂).comp (Entire.into_equiv B.first_equiv k)

end Double

end
end Entire
end Positive
end WeakUnits.Theta
