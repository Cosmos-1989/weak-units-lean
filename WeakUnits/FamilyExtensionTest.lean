module
public import WeakUnits.UniversalHornFamily

@[expose] public section

/-! # From extension on horns to lifting over an arbitrary base -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

def Extension (Z : Simp) : Prop :=
  ∀ n i, 0 < n → i ≤ n → ∀ F : Family (horn n i).toSimp Z, Fills (fst F) →
    ∃ G : Family (simplex n) Z, Fills (fst G) ∧ pull G (horn n i).incl = F

theorem classifier_kan (h : Extension Z) : KanObject (codes Z) := by
  apply (object_test _).mpr
  intro n i l k a
  obtain ⟨G,q,u⟩ := h n i l k _ (fills_pull (universal_fills Z) a.asMap)
  have w : (horn n i).incl.thenMap (name G q) = a.asMap := by
    apply unique
    change pull (pull (universal Z) (name G q)) (horn n i).incl = _
    rw [compute]
    exact u
  exact ⟨(name G q).partial,PartialMap.ext fun {m} x t =>
    congrArg (fun f : Map (horn n i).toSimp (codes Z) => @f.app m ⟨x,t⟩) w⟩

theorem strong {F : Family X Z} (h : Extension Z) (k : Fills (fst F)) :
    KanFibration (fst F) := by
  have a : KanFibration (fst (universal Z)) :=
    fibration (universal_fills Z) (classifier_kan h)
  have b : KanFibration (fst (pull (universal Z) (name F k))) :=
    fun u w => lifts_pull (a u w) _
  intro T U R j w
  exact Eq.mp (congrArg (fun G => Lifts (fst G) j) (compute F k)) (b j w)

end
end WeakUnits.Pasting.Horn.Classifier
