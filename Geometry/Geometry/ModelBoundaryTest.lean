module
public import Geometry.RecursiveBoundaryCriterion
public import Geometry.GridModelTests

@[expose] public section

/-! # A test on objects and iterated hom sets for the two Mathlib complete grid models -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
open Sites.InnerTuples.Detection (dk Homs)
open Theta.Positive.Rect.Multi (Onto)
namespace Models
variable {n : ℕ} {F G : Diagrams n} (f : F ⟶ G)

open Sites.InnerTuples.Detection (Method Recursive)

theorem on_models (b : Method) : letI := structureOn (truncatedGrid n)
    IsFibrant F → IsFibrant G → (WeakEquivalence f ↔ Recursive b n (indexedMap f)) := by
  intro h k
  exact (on_fibrant _ f h k).trans ((evaluated f).symm.trans (Sites.InnerTuples.Detection.criterion b _
    ((truncated _).mp h) ((truncated _).mp k)))

theorem boundary_test (b : Method) : letI := structureOn (truncatedGrid n)
    WeakEquivalence f ↔ Recursive b n (indexedMap ((reflect (truncatedGrid n)).map f)) := by
  exact (detects _ f).trans ((evaluated _).symm.trans
    (Sites.InnerTuples.Detection.criterion b _ (replaced (truncatedGrid n) F) (replaced (truncatedGrid n) G)))

theorem all_dimensions (b : Method) :
    tests (truncatedGrid n) f ↔ Recursive b n (indexedMap ((reflect (truncatedGrid n)).map f)) :=
  (weak _ f).symm.trans (boundary_test f b)

theorem complete_test {X Y : Diagrams (n+1)} (g : X ⟶ Y) :
    letI := structureOn (unrestricted (n+1))
    let q := indexedMap ((reflect (unrestricted (n+1))).map g)
    WeakEquivalence g ↔ Onto (n := n) (Sites.readMap q) ∧ Homs q := by
  have k (T : Diagrams (n+1)) := (folded_iff ((reflect (unrestricted (n+1))).obj T)).mp
    (replaced (unrestricted (n+1)) T)
  exact (detects _ g).trans ((evaluated _).symm.trans (dk _ (k X) (k Y)))

end Models
end
end WeakUnits.Geometry.Multi.Global
