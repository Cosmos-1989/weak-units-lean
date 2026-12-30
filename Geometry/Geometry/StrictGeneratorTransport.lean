module
public import Geometry.ComputadGeneratorCategory
public import Geometry.StrictDomainTransport
public import Geometry.ThreeGeneratorPairs

@[expose] public section

/-! # Functoriality under arbitrary maps of the free strict generators -/
namespace WeakUnits.Geometry.Subdivision.Generators
open CategoryTheory StrictTower
open StrictTower.Globes.Internal.Computad
open StrictTower.Computad (Three)
open Rewriting.Computad (Map₃)
noncomputable section
variable {P Q : Globes.Internal.Computad}
open StrictComputad
open Sites.PresentationColimits.Weighted.Change
/-- The categories are identified over their actual strict domain
functors. Isomorphisms on the punctured diagrams commute with the
full inclusions, and the new labels are postcomposites on the nose. -/
def PreservesCharts (P Q : Globes.Internal.Computad) (F : Three.Hom P.T Q.T) : Prop :=
  ∀ r : P.Arrow, ∃ U : IsoCat (All P r) (All Q (Three.mul r F)),
    ∃ V : IsoCat (Proper P r) (Proper Q (Three.mul r F)),
    U.functor ⋙ domains Q (Three.mul r F) = domains P r ∧
    V.functor ⋙ domainsProper Q (Three.mul r F) = domainsProper P r ∧
    V.functor ⋙ inclusion Q (Three.mul r F) = inclusion P r ⋙ U.functor ∧
    ∀ p : All P r, HEq (U.functor.obj p).label (Three.mul p.label F)

theorem charts {F : Three.Hom P.T Q.T} (h : Preserves P Q F) : PreservesCharts P Q F :=
  fun r => ⟨change h r, changeProper h r, domains_eq h r, domains_proper h r,
    proper_natural h r, fun p => heq_of_eq (on_labels h r p)⟩

/-- The functoriality assertion following the pasting theorem.
We require preservation of the three positive-dimensional generating
families. The map on objects is inferred even in the presence of
isolated vertices. -/
theorem generator_transport (F : Three.Hom P.T Q.T)
    (a : ∀ i, ∃ j, (Globes.cells 3 1).map F (P.named₁ i) = Q.named₁ j)
    (b : ∀ i, ∃ j, (Globes.cells 3 2).map F (P.named₂ i) = Q.named₂ j)
    (c : ∀ i, ∃ j, (Globes.cells 3 3).map F (P.named₃ i) = Q.named₃ j) :
    (description 3).LiftsDecompositions F ∧ PreservesCharts P Q F ∧
    ∃ s : Substitutions P Q, (realizeMap (P := P) (Q := Q) s).val = F ∧ ThreePairs s ∧
      ∀ t : Substitutions P Q, (realizeMap (P := P) (Q := Q) t).val = F → t = s := by
  have h : Preserves P Q F := preserves_iff.mpr ⟨a,b,c⟩
  obtain ⟨s,e⟩ := realize_full (P := P) (Q := Q) ⟨F,h⟩
  have d := congrArg Subtype.val e
  exact ⟨h.decompositions,charts h,s,d,three_pairs s,
    fun t u => realize_faithful (P := P) (Q := Q) (Subtype.ext (u.trans d.symm))⟩

end
end WeakUnits.Geometry.Subdivision.Generators
