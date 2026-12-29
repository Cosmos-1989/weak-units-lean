module
public import WeakUnits.ZeroTowerSets

@[expose] public section

/-! # Full faithfulness at zero and the Dwyer–Kan test by bijections -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

def lift {X Y : Type} (g : X → Y) : Arrow (asModel X) (asModel Y) where
  code := (⟨fun _ => g,fun p => False.elim p⟩ :
    Step (FaceMap.ident (initial 0)) (objects X 0) (objects Y 0))
  marked := by
    intro _ i
    exact Fin.elim0 i

theorem lift_apply {X Y : Type} (g : X → Y) :
    underlying (lift g) = g := rfl

theorem faithful : Function.Injective (underlying (A := A) (B := B)) := by
  have h : ∀ X Y, Function.Injective (underlying (A := asModel X) (B := asModel Y)) := by
    rintro X Y ⟨p,r⟩ ⟨q,s⟩ e
    have u : p = q := by
      change (p : Step (FaceMap.ident (initial 0)) (objects X 0) (objects Y 0)) = q
      apply Step.ext
      rintro ⟨⟩ t
      exact congrFun e t
    cases u
    rfl
  have a := h (carrier A) (carrier B)
  rw [section_eq,section_eq] at a
  exact a

theorem full : Function.Surjective (underlying (A := A) (B := B)) := by
  have h : ∀ X Y, Function.Surjective (underlying (A := asModel X) (B := asModel Y)) :=
    fun _ _ g => ⟨lift g,rfl⟩
  have a := h (carrier A) (carrier B)
  rw [section_eq,section_eq] at a
  exact a

theorem ident (A : Model 0) : underlying (Arrow.id A) = id := by
  unfold underlying Tower.onValues
  rw [Arrow.read_id]
  exact funext (Tower.Strict.app_id _ _ _)

theorem compose (p : Arrow A B) (q : Arrow B D) :
    underlying (p.seq q) = (underlying q) ∘ (underlying p) := by
  unfold underlying Tower.onValues
  rw [Arrow.read_seq]
  exact funext (Tower.Strict.app_seq p.read q.read _ _)

end Ground
end
end WeakUnits.Cells.Native.Globular
