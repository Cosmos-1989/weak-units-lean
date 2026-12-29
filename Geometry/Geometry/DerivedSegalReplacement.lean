module
public import Geometry.InertSegalCriterion
public import Geometry.PresheafWeakMaps

@[expose] public section

/-! # Fibrant resolutions preserve and reflect the derived unit on globes -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open Presented
variable {U V T : Full (theta d)}

theorem transport {F G : PositiveDiagram (site d)} (f : F ⟶ G)
    (h : ∀ i, Small.weak (f.app i)) :
    Right.segal F ↔ Right.segal G := by
  rw [Right.segal_iff,Right.segal_iff]
  apply Globes.transfer_full (readPositiveMap ((Right.models _).map f))
    (Right.fibrantValues F) (Right.fibrantValues G)
  intro x
  exact (Right.detects _).mpr ((Small.weak_iff _).mp (h (op x)))

abbrev replace (F : Full (theta d)) := (fibrantDiagrams _).replacement.obj F

theorem replacement_weak (F : Full (theta d)) :
    pointwise _ ((fibrantDiagrams _).unit.app F) :=
  (basic_iff _).mp ((fibrantDiagrams _).unit_tested F)

theorem resolved_iff (F : Full (theta d)) :
    Right.segal (outer F) ↔ SegalFibrant (Support.thetaSystem d) (Sites.read (replace F)) := by
  refine Iff.trans ?_ (full_iff (replace F) ((fibrantDiagrams _).replaced F))
  exact transport (Functor.whiskerLeft (Sites.inclusion (site d)).op
    ((fibrantDiagrams _).unit.app F))
    (fun x => replacement_weak F ((Sites.inclusion (site d)).op.obj x))

end Inert
end
end WeakUnits.Geometry.Sites
