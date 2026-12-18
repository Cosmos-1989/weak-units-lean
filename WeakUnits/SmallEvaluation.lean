module
public import WeakUnits.SmallRows

@[expose] public section

/-! # Naturality of the inverse evaluation in degrees zero and one -/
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

theorem composition (l : d ≤ 1) (u : Arrow a b) (h : Increasing u)
    (f : C.hom s t) (p : Hom (block b t) (block d r)) (e : Increasing p.outer)
    (z : (R.obj (d,r)).obj n) :
    (low O l (mul (uniform u f) p) (h.comp e)).app z =
      (act R u h f).app ((low O l p e).app z) := by
  have v : b ≤ d := Runs.size e
  cases b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero (Runs.size h)
    exact (vertex_move O u h f p.outer e z).symm
  | succ b =>
    obtain rfl : b = 0 := by omega
    obtain rfl : d = 1 := by omega
    obtain ⟨g,rfl⟩ : ∃ g, p = uniform (Arrow.ident 1) g := ⟨_,determined p e⟩
    have e₁ := block_mul u (Arrow.ident _) f g
    have w {p q : Hom (block a s) (block 1 r)} (j : Increasing p.outer) (k : Increasing q.outer)
        (e : p = q) : (low O l p j).app z = (low O l q k).app z := by subst p; rfl
    exact (w _ (h.comp (Increasing.ident _)) e₁.symm).trans
      ((on_uniform O _ _ _ _ _).trans (act_comp R h (Increasing.ident _) f g z).symm)

def extendLow (t : C.Obj) (l : b ≤ 1) :
    Map (R.obj (b,t)) ((extended R).obj (block b t)) where
  app z :=
    { val _ :=
        { app q := (low O l q.1.2.val q.1.2.property.1).app ((R.obj _).act q.2 z)
          natural w q := (congrArg (low O l _ q.1.2.property.1).app
            ((R.obj _).comp w q.2 z).symm).trans ((low O _ _ q.1.2.property.1).natural w _) }
      natural f h q := composition O l f.1 h.1 f.2 q.1.2.val q.1.2.property.1 _ }
  natural u z := Mor.ext fun _ _ q => congrArg (low O l _ q.1.2.property.1).app ((R.obj _).comp q.2 u z)

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
