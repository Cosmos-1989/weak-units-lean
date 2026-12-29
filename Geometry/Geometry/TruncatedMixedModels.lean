module
public import Geometry.RectangularQuillenTheorem
public import WeakUnits.MixedPaths

@[expose] public section

/-! # Intermediate truncated model categories and their diagonal Quillen equivalences -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Mixed (CSS shape diagonal)
variable {j r k l : ℕ}

def bounded (n r : ℕ) : Presented (shape n r) where
  models X := Mixed.Truncated n r (read X)
  condition := Mixed.Truncated n r
  theory := Mixed.Presentation.bounded n r
  agrees := ⟨fun _ => Iff.rfl,fun h => (fibrant_iff _).mpr h.1.fibrant⟩

theorem bounded_fibrant (X : Full (shape n r)) : letI := Recognition.model (bounded n r)
    IsFibrant X ↔ CSS n r (read X) ∧ Mixed.Bounded n r (read X) :=
  Recognition.fibrant _ _

theorem bounded_step (n r : ℕ) :
    AtSites (bounded (n+1) r) (bounded n (r+1)) (diagonal n r).toFun :=
  change_of_site _ _ _ (Mixed.truncated_comparison n r)

theorem bounded_chain {F : Theta.Fun (shape k l) (shape n r)} (p : Mixed.Path j n r k l F) :
    AtSites (bounded n r) (bounded k l) F := by
  induction p with
  | empty => exact identity (fun _ => Iff.rfl)
  | step n r _ ih => exact AtSites.comp (bounded_step n r) ih

theorem chain_both {F : Theta.Fun (shape k l) (shape n r)} (p : Mixed.Path j n r k l F) :
    AtSites (mixed n r) (mixed k l) F ∧ AtSites (bounded n r) (bounded k l) F :=
  ⟨chain p.unrestricted (fun _ => Iff.rfl) (fun _ => Iff.rfl),bounded_chain p⟩

theorem truncated_chain (n : ℕ) :
    AtSites (topTheta n) (truncatedGrid n) (rho n).toFun :=
  change (P := bounded n 0) (Q := bounded 0 n) (P' := topTheta n) (Q' := truncatedGrid n) (fun _ => Iff.rfl)
    (fun _ => Mixed.last_truncated (r := n)) (bounded_chain (Mixed.whole n))

theorem chain_on_grids (n : ℕ) : letI := Recognition.model (topTheta n)
    letI := structureOn (truncatedGrid n)
    QuillenEquivalence (grid n) := compare _ _ (truncated_chain n)

end
end WeakUnits.Geometry.Sites.Rectangular
