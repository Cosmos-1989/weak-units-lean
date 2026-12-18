module
public import WeakUnits.RealizedLevels

@[expose] public section

/-! # Dwyer–Kan equivalences of strict maps computed in a complete globular model -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

open Theta.Positive.Outer (CompleteSegal ob)
open Theta.Positive.Realization (Pointwise)
open Pasting (Simp SimpIso HEquiv)
namespace Model
noncomputable section

open Level
open Pasting (Map discrete)
variable {A B : Four.{0}}

namespace MapOver
variable {U : Data A} {V : Data B} {f : StrictMap A B}
  (m : MapOver U V f) (u : Valid U) (v : Valid V)

include u v

theorem top : Level.Equivalence m.four ↔
    ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a) := by
  have j (a) := Pasting.test_discrete ((m.four a).val (theta 0).pt) (f.four.val a)
    (object_kan (v.k₄ _).fibrant.injective _) (u.sees₄ a) (v.sees₄ _) (fun x => by
      rw [u.value₄]
      exact (m.cells a x).trans (congrArg _ (v.value₄ _ (f.four.val a x)).symm))
  refine ⟨fun w a => (j a).mp (w _ _),fun h a x => ?_⟩
  have t : x = (theta 0).pt := Subsingleton.elim (α := Unit) _ _
  exact t.symm ▸ (j a).mpr (h a)

theorem criterion : Pointwise (m.base PUnit.unit) ↔ StrictMap.Weak f := by
  have w : Pointwise (m.base PUnit.unit) ↔ Level.Equivalence m.base :=
    ⟨fun h _ => h,fun h => h _⟩
  rw [w,StrictMap.weak_iff_test u.coherent v.coherent,
    advance _ _ _ _ u.k₀ v.k₀ u.onto₀ v.onto₀ v.sees₀ m.holds₀ m.square₁,
    advance _ _ _ _ u.k₁ v.k₁ u.onto₁ v.onto₁ v.sees₁ m.holds₁ m.square₂,
    advance _ _ _ _ u.k₂ v.k₂ u.onto₂ v.onto₂ v.sees₂ m.holds₂ m.square₃,
    advance _ _ _ _ u.k₃ v.k₃ u.onto₃ v.onto₃ v.sees₃ m.holds₃ m.square₄,
    m.top u v]
  exact ⟨fun w => ⟨w.1 PUnit.unit,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2⟩,
    fun h => ⟨fun _ => h.obj,h.one,h.two,h.three,h.four⟩⟩

theorem weak_iff_local : StrictMap.Weak f ↔ Realization.Local (m.base PUnit.unit) :=
  (m.criterion u v).symm.trans ⟨Realization.Pointwise.local,
    fun h => h.pointwise (u.k₀ _) (v.k₀ _)⟩

theorem unital (w : Pointwise (m.base PUnit.unit)) : StrictMap.Unital f :=
  ((m.criterion u v).mp w).unital v.coherent
end MapOver

end
end Model
end WeakUnits.Cells
