module
public import Geometry.ModelBoundaryTest
public import Geometry.DiscreteReplacements

@[expose] public section

/-! # Independence of the recursive boundary test from the fibrant completion and the chosen comparison -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
open Sites.InnerTuples.Detection (Method Recursive)
open Sites.InnerTuples.Detection (dk Homs)
open Theta.Positive.Rect.Multi (Onto)
namespace Models
variable {n : ℕ} {F G : Diagrams n} (f : F ⟶ G)

variable {X Y : Diagrams n} (u : F ⟶ X) (v : G ⟶ Y) (g : X ⟶ Y)

theorem across (b : Method) (s : f ≫ v = u ≫ g) : letI := structureOn (truncatedGrid n)
    WeakEquivalence u → WeakEquivalence v → IsFibrant X → IsFibrant Y →
    (WeakEquivalence f ↔ Recursive b n (indexedMap g)) := by
  let := structureOn (truncatedGrid n)
  intro hu hv hx ky
  refine Iff.trans ?_ (on_models g b hx ky)
  exact ⟨fun _ => weakEquivalence_of_precomp_of_fac s.symm,
    fun _ => weakEquivalence_of_postcomp_of_fac s⟩

variable {A B : (tamsamani n).Obj} (q : (tamsamani n).Hom A B)

theorem any_completion (b : Method) (i : input A ⟶ X) (j' : input B ⟶ Y)
    (s : (j n).map q.hom ≫ j' = i ≫ g) : letI := structureOn (truncatedGrid n)
    WeakEquivalence i → WeakEquivalence j' → IsFibrant X → IsFibrant Y →
    ((tamsamani n).weak q ↔ Recursive b n (indexedMap g)) :=
  fun h k r t => (two_tests q).2.trans (across _ i j' g b s h k r t)

theorem completion_test (b : Method) :
    (tamsamani n).weak q ↔
      Recursive b n (indexedMap ((completion n).map ((j n).map q.hom))) :=
  any_completion _ q b _ _ ((unit n).naturality ((j n).map q.hom))
    (two_replacements A).2.2.2 (two_replacements B).2.2.2
    (two_replacements A).2.1 (two_replacements B).2.1

end Models
end
end WeakUnits.Geometry.Multi.Global
