module
public import Geometry.FullSubcomplex
public import Geometry.InvertingQuasicategories

@[expose] public section

/-! # Diagrams in a full simplicial subcomplex are cut out at the vertices -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u

open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams)
variable {X Y Z K L : SSet.{u}} {P : X _⦋0⦌ → Prop}

def valuesIn (K : SSet.{u}) (P : X _⦋0⦌ → Prop) (v : (diagrams K X) _⦋0⦌) : Prop :=
  ∀ k, P (((ihom.ev K).app X).app (op ⦋0⦌) (k,v))

theorem values_iff (P : X _⦋0⦌ → Prop) (f : K ⟶ X) :
    valuesIn K P (vertices K X f) ↔ ∀ k, P (f.app (op ⦋0⦌) k) := by
  have w (k : K _⦋0⦌) :
      (((ihom.ev K).app X).app (op ⦋0⦌) (k,vertices K X f)) = f.app _ k := by
    have r := vertices_evaluate k f
    have h : (SimplicialHo.pointIn k).app _ PUnit.unit = k :=
      (SSet.unitHomEquiv K).apply_symm_apply k
    change ((ihom.ev K).app X).app (op ⦋0⦌)
      ((SimplicialHo.pointIn k).app _ PUnit.unit,vertices K X f) = _ at r
    rwa [h] at r
  unfold valuesIn
  simp only [w]

def intoDiagrams (K : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    diagrams K (full P : SSet) ⟶ (full (valuesIn K P) : SSet) :=
  fullLift (P := valuesIn K P) ((ihom K).map (full P).ι) (by
    intro v
    obtain ⟨f,rfl⟩ := (vertices K _).surjective v
    rw [vertices_post, values_iff]
    exact fun k => full_at (f.app _ k))

def fromDiagrams (K : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    (full (valuesIn K P) : SSet) ⟶ diagrams K (full P : SSet) :=
  curry (fullLift (P := P) (uncurry (full (valuesIn K P)).ι) (by
    rintro ⟨k,z⟩
    rw [uncurry_eq]
    exact (full_at z) k))

theorem fromDiagrams_map (K : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    fromDiagrams K P ≫ (ihom K).map (full P).ι = (full (valuesIn K P)).ι := by
  rw [fromDiagrams, ← curry_natural_right, fullLift_ι, curry_uncurry]

/-- This identification is an isomorphism of simplicial sets for an
arbitrary indexing simplicial set. -/
def fullDiagramIso (K : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    diagrams K (full P : SSet) ≅ (full (valuesIn K P) : SSet) where
  hom := intoDiagrams K P
  inv := fromDiagrams K P
  hom_inv_id := by
    apply (cancel_mono ((ihom K).map (full P).ι)).mp
    rw [Category.assoc, fromDiagrams_map, Category.id_comp]
    rfl
  inv_hom_id := by
    apply (cancel_mono (full (valuesIn K P)).ι).mp
    rw [Category.assoc, intoDiagrams, fullLift_ι, fromDiagrams_map, Category.id_comp]

theorem fullDiagramIso_map (K : SSet.{u}) (P : X _⦋0⦌ → Prop) :
    (fullDiagramIso K P).hom ≫ (full (valuesIn K P)).ι = (ihom K).map (full P).ι := rfl

end
end WeakUnits.Geometry.Joyal
