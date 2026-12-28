module
public import Geometry.PresheafFamilyCones
public import Geometry.CylinderDetection

@[expose] public section

/-! # Comparison by the actual coproduct inclusions and projections of the mapping-cylinder functor -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Family
variable (F : I → PositiveDiagram n)

abbrev completedAt (i : I) := (realization n).obj (F i)
abbrev original (i : I) := Realization.realize (tags F i)

def fromSum : ∐ completedAt F ⟶ (realization n).obj (union F) :=
  Sigma.desc fun i => (realization n).map (inj F i)

def toProduct : (realization n).obj (tuple F) ⟶ ∏ᶜ completedAt F :=
  Pi.lift fun i => (realization n).map (proj F i)

theorem inject_sum (i : I) :
    Sigma.ι (completedAt F) i ≫ fromSum F = (realization n).map (inj F i) :=
  Sigma.ι_comp_desc _ _

theorem product_project (i : I) :
    toProduct F ≫ Pi.π (completedAt F) i = (realization n).map (proj F i) :=
  Pi.lift_comp_π _ _

def sumIso : Explicit.tagged (original F) ≅ ∐ completedAt F :=
  Explicit.sumIso _ ≪≫
    Sigma.mapIso (f := Explicit.terms (original F)) (g := completedAt F) fun i => (iso (tags F i)).symm

def prodIso : Explicit.tuples (original F) ≅ ∏ᶜ completedAt F :=
  Explicit.prodIso _ ≪≫
    Pi.mapIso (f := Explicit.terms (original F)) (g := completedAt F) fun i => (iso (tags F i)).symm

theorem sum_leg (i : I) :
    Explicit.inject (original F) i ≫ (sumIso F).hom =
      (iso (tags F i)).inv ≫ Sigma.ι (completedAt F) i := by
  erw [sumIso,Iso.trans_hom,← Category.assoc,Explicit.sum_injection,Sigma.ι_mapIso_hom]
  rfl

theorem prod_leg (i : I) :
    (prodIso F).hom ≫ Pi.π (completedAt F) i =
      Explicit.project (original F) i ≫ (iso (tags F i)).inv := by
  erw [prodIso,Iso.trans_hom,Category.assoc,Pi.mapIso_hom_π,← Category.assoc,Explicit.prod_projection]
  rfl

end Family

end
end WeakUnits.Geometry.Sites.MarkedCompletion
