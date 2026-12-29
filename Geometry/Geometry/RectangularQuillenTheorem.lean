module
public import Geometry.MixedModelStructures
public import Geometry.TransportedQuillen
public import Geometry.GridModelTests

@[expose] public section

/-! # Diagonal restriction and Mathlib right Kan extension on ordinary multisimplicial diagrams -/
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

abbrev restrictGrid (n : ℕ) : Full (theta n) ⥤ Diagrams n :=
  pull (rho n).toFun ⋙ (diagrams n).inverse

abbrev extendGrid (n : ℕ) : Diagrams n ⥤ Full (theta n) :=
  (diagrams n).functor ⋙ (functor (rho n).toFun).op.ran

def grid (n : ℕ) : restrictGrid n ⊣ extendGrid n :=
  (mathlib (rho n).toFun).comp (diagrams n).toEquivalence.symm.toAdjunction

theorem compare (P : Presented (theta n)) (Q : Presented (product n))
    (h : AtSites P Q (rho n).toFun) : letI := Recognition.model P
    letI := structureOn Q
    QuillenEquivalence (grid n) := by
  let := Recognition.model P
  let := Recognition.model Q
  let := structureOn Q
  exact h.standard.comp (reindex (diagrams n).toEquivalence)

/-- The whole chain on complete objects, evaluated on the ordinary
product of simplex categories. -/
theorem complete (n : ℕ) : letI := Recognition.model (completeTheta n)
    letI := structureOn (unrestricted n)
    QuillenEquivalence (grid n) := compare _ _ (full n)

/-- The same adjunction on the models with 0-truncated top homs. -/
theorem truncated (n : ℕ) : letI := Recognition.model (topTheta n)
    letI := structureOn (truncatedGrid n)
    QuillenEquivalence (grid n) := compare _ _ (top n)

theorem boundary (A : Full (theta n)) : letI := Recognition.model (topTheta n)
    letI := structureOn (truncatedGrid n)
    ∀ {T : Diagrams n}, IsFibrant T → ∀ p : (restrictGrid n).obj A ⟶ T,
      WeakEquivalence p ↔ WeakEquivalence ((grid n).homEquiv A T p) :=
  by
    let := Recognition.model (topTheta n)
    let := structureOn (truncatedGrid n)
    intro T k p
    exact (truncated n).test k p

end
end WeakUnits.Geometry.Sites.Rectangular
