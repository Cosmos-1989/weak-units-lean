module
public import Geometry.MultisimplicialModel
public import Geometry.GridDetection

@[expose] public section

/-! # The injective, complete Segal and truncated model structures on the same grids -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models

abbrev injective (n : ℕ) := Sites.Presented.fibrantDiagrams (product n)

def Levelwise (f : F ⟶ G) := ∀ i, Small.weak (f.app i)

theorem levels (f : F ⟶ G) : letI := structureOn (injective n)
    WeakEquivalence f ↔ Levelwise f :=
  (weak _ _).trans ((Sites.Presented.basic_iff (indexedMap f)).trans (evaluated f))

theorem on_fibrant (f : F ⟶ G) : letI := structureOn P
    IsFibrant F → IsFibrant G → (WeakEquivalence f ↔ Levelwise f) := by
  intro h k
  exact (weak P _).trans ((P.on_models (indexedMap f) ((fibrant P _).mp h)
    ((fibrant P _).mp k)).trans (evaluated f))

theorem complete (F : Diagrams n) : letI := structureOn (unrestricted n)
    IsFibrant F ↔ Folded F := fibrant _ _

theorem truncated (F : Diagrams n) : letI := structureOn (truncatedGrid n)
    IsFibrant F ↔ Sites.iterated n (indexed F) := fibrant _ _

theorem equivalence (f : F ⟶ G) : letI := structureOn (unrestricted n)
    WeakEquivalence f ↔ tested n f := (weak _ _).trans (unrestricted_test f)

theorem replacement (F : Diagrams n) : letI := structureOn P
    IsFibrant ((reflect P).obj F) ∧ Cofibration ((embed P).app F) ∧
    WeakEquivalence ((embed P).app F) :=
  ⟨(fibrant P _).mpr (replaced P F),(cofibration P _).mpr (monic P F),
    (weak P _).mpr (test_unit P F)⟩

theorem detects (f : F ⟶ G) : letI := structureOn P
    WeakEquivalence f ↔ Levelwise ((reflect P).map f) :=
  (weak P _).trans (detect P f)

end Models
end
end WeakUnits.Geometry.Multi.Global
