module
public import Geometry.TransportedModel
public import Geometry.ModelPresentations
public import Geometry.GridLocalizations

@[expose] public section

/-! # Model structures on Mathlib diagrams indexed by a finite product of simplex categories -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models

@[instance_reducible] def structureOn : ModelCategory (Diagrams n) := by
  let := Sites.Recognition.model P
  exact Transported.model (diagrams n).toEquivalence

theorem weak (u : F ⟶ G) : letI := structureOn P
    WeakEquivalence u ↔ tests P u := by
  let := Sites.Recognition.model P
  exact (Transported.weak (diagrams n).toEquivalence u).trans
    (Sites.Recognition.equivalences P (indexedMap u))

theorem cofibration (u : F ⟶ G) : letI := structureOn P
    Cofibration u ↔ Mono u := by
  let := Sites.Recognition.model P
  refine (Transported.left (diagrams n).toEquivalence u).trans
    ((Sites.Recognition.left P (indexedMap u)).trans ?_)
  exact ⟨fun h => (diagrams n).functor.mono_of_mono_map h,
    fun _ => inferInstanceAs (Mono ((diagrams n).functor.map u))⟩

theorem fibration (u : F ⟶ G) : letI := structureOn P
    letI := Sites.Recognition.model P
    Fibration u ↔ Fibration (indexedMap u) := by
  let := Sites.Recognition.model P
  exact Transported.right (diagrams n).toEquivalence u

theorem fibrant (F : Diagrams n) : letI := structureOn P
    IsFibrant F ↔ P.models (indexed F) := by
  let := Sites.Recognition.model P
  exact (Transported.fibrant (diagrams n).toEquivalence F).trans
    (Sites.Recognition.fibrant P (indexed F))

theorem cofibrant (F : Diagrams n) : letI := structureOn P
    IsCofibrant F := by
  let := Sites.Recognition.model P
  exact (Transported.cofibrant (diagrams n).toEquivalence F).mpr
    (Sites.Recognition.cofibrant P (indexed F))

end Models
end
end WeakUnits.Geometry.Multi.Global
