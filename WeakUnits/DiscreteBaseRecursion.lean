module
public import WeakUnits.DiscreteBottomHom

@[expose] public section

/-! # All recursive boundaries with sets at the bottom and stability under arbitrary products -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
noncomputable section
variable {B C : Type} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
namespace Tower

variable {n : Nat} {V : Tower w S n} {A : Layer S} {h : d < w} {U : Tower w A.next n}

theorem Presentation.stable (r : Recursive V) (P : ∀ a, Presentation V a) :
    Assembly.stable V.marks (fun a => (P a).label) :=
  (Assembly.stable_comparison V.marks _ (fun a => (P a).complete) (fun a => (P a).compare)
    (fun a => (P a).weak) (fun a => (P a).agrees)).mp r.products

namespace Recursive

def actual : {n : Nat} → {V : Tower w S n} → Recursive V → (a : B) → Presentation V a
  | 0,V,_ => V.discrete
  | _+1,_,r => r.present

theorem stable (r : Recursive V) :
    Assembly.stable V.marks (fun a => (r.actual a).label) :=
  Presentation.stable r _

theorem base {V : Tower w S 0} (r : Recursive V) (a : B) :
    (r.actual a).obj = ground (value V.system a) := rfl

variable (r : Recursive (step h A U))

theorem outer (a : B) : (r.actual a).obj = r.test.target a := rfl

theorem adjacent (b : A.Ends) :
    ∃ t : Transform (r.tail.actual b).obj
        (Labels.room (N := U.system) (h := h) b (r.actual b.wall).label),
      Pointwise t ∧ Related ((r.tail.actual b).compare.thenMap t) (r.test.compare b) ∧
      ∀ u, Related ((r.tail.actual b).compare.thenMap u) (r.test.compare b) → Related t u := by
  cases n with
  | zero =>
    obtain ⟨w,l,c,_⟩ := bottom_fixed r b
    have j : Related ((U.discrete b).compare.thenMap (bottom r b)) (r.test.compare b) :=
      Quotient.sound (Components.Path.step ⟨w,l,c⟩)
    refine ⟨bottom r b,bottom_equivalence r b,j,?_⟩
    intro u e
    exact (Entire.into_equiv (U.discrete b).weak
      (r.test.inner_complete b).fibrant.injective).one (j.trans e.symm)
  | succ n => exact r.homs b (r.tail.actual b)

end Recursive

end Tower
end
end WeakUnits.Cells.Native
