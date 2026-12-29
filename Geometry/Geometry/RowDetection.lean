module
public import Geometry.EveryTupleVertex

@[expose] public section

/-! # Recovery of an outer row from the object spaces and all fibres at tuples of actual vertices -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForRowDetection : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

variable {m} {n : ℕ}
open Prolong.Full (Regular)
open KanQuillen.Fibres (cover compare)

theorem recover (h : Regular (read U)) (k : Fibrant V)
    (u : row U m ⟶ row V n) (v : vertices U m ⟶ vertices V n)
    (d : u ≫ evaluate V n = evaluate U m ≫ v) (e : pointwise I v)
    (r : ∀ z : Tuple.Points (read U) m, ∃ t : Tuple.Points (read V) n,
      tuplePoint U z ≫ v = tuplePoint V t ∧
      ∃ b : fibre U z ⟶ fibre V t,
        b ≫ includeFibre V t = includeFibre U z ≫ u ∧ pointwise I b) : pointwise I u := by
  have hu : Fibrant U := (fibrant_iff _).mpr h.injective
  intro a
  have ku := Evaluation.evaluated (fibrantDiagrams I) _ a (fibration U m hu)
  have kv := Evaluation.evaluated (fibrantDiagrams I) _ a (fibration V n k)
  apply (KanQuillen.weak _).mp
  refine cover ku kv (NatTrans.congr_app d a) ((KanQuillen.weak _).mpr (e a)) (weak U m a h) ?_
  intro x S T i f j g w y l l₁ l₂
  let z := labels U x
  obtain ⟨t,c,b,b₁,b₂⟩ := r z
  have s := (strict V t).app a
  have t₁ : (tuplePoint U z).app a ≫ v.app a = (tuplePoint V t).app a :=
    NatTrans.congr_app c a
  rw [← t₁] at s
  have q : b ≫ terminal.from _ = terminal.from _ := Subsingleton.elim _ _
  exact compare ku kv (pointIso a).hom (represents U a x) (by infer_instance)
    w y ((strict U z).app a) s l₁ l₂ (NatTrans.congr_app b₁ a)
    (NatTrans.congr_app q a) ((KanQuillen.weak _).mpr (b₂ a))

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
