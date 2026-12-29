module
public import Geometry.SmallSimplicialProducts

@[expose] public section

/-! # Kan–Quillen equivalences for the two canonical maps to products of mapping spaces -/
namespace WeakUnits.Geometry.KanQuillen.Sections
open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
open Theta.Positive.Rect.Algebra.DwyerKan
open Theta.Positive.Rect.Algebra.DwyerKan.Derived
variable {n : ℕ} {U V : Theta.Pre (product (n+1))}

open Limits
namespace DerivedProducts
variable {I : Type} (E : I → Pasting.Simp)
open Theta.Positive.Assembly (fullSum fullProd project includeSum)
local instance modelForDerivedFamilyTests : ModelCategory SSet.{0} := model
variable (R : I → Theta.Pre (product (n+1)))

def cone (U : Theta.Pre (product (n+1))) :
    diagram (Derived.maps U (fullProd R)) ⟶ ∏ᶜ terms (fun i => Derived.maps U (R i)) :=
  arrow (toProduct U R) ≫ (iso _).hom

def cocone (V : Theta.Pre (product (n+1))) :
    diagram (Derived.maps (fullSum R) V) ⟶ ∏ᶜ terms (fun i => Derived.maps (R i) V) :=
  arrow (fromSum R V) ≫ (iso _).hom

theorem by_projection (i : I) :
    cone R U ≫ Pi.π (terms (fun i => Derived.maps U (R i))) i = arrow (post (project R i) U) := by
  rw [cone,Category.assoc,projection]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => project_at t i

theorem by_injection (i : I) :
    cocone R V ≫ Pi.π (terms (fun i => Derived.maps (R i) V)) i = arrow (pre (includeSum R i) V) := by
  rw [cocone,Category.assoc,projection]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => inject_at t i

theorem to_limit {K : Pasting.Simp} {E : I → Pasting.Simp}
    {f : Pasting.Map K (Pasting.Families.pi E)} (h : Pasting.HEquiv f) :
    WeakEquivalence (arrow f ≫ (iso E).hom) := by
  have w : WeakEquivalence (arrow f) :=
    (weak_arrow _).mpr ((Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv h))
  infer_instance

theorem cone_weak (U : Theta.Pre (product (n+1))) (d : ∀ i, Input (R i)) :
    WeakEquivalence (cone R U) :=
  to_limit (Derived.products U d)

theorem cocone_weak (d : ∀ i, Input (R i)) (e : Input V) :
    WeakEquivalence (cocone R V) :=
  to_limit (Derived.coproducts d e)

end DerivedProducts
end
end WeakUnits.Geometry.KanQuillen.Sections
