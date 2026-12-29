module
public import Geometry.CompletedComponentTests

@[expose] public section

/-! # A limiting cone for the pointwise product of simplicial sets -/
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

abbrev terms := fun i => diagram (E i)
abbrev tuples := diagram (Pasting.Families.pi E)
abbrev coordinate (i : I) : tuples E ⟶ terms E i :=
  arrow (Pasting.Families.atCoord E i)

def lift {K : SSet.{0}} (f : ∀ i, K ⟶ terms E i) : K ⟶ tuples E :=
  (counit K).inv ≫ arrow (X := fromSet K) (Y := Pasting.Families.pi E)
    ⟨fun t i => (extract (f i)).app t,fun u t => funext fun i => (extract (f i)).natural u t⟩

theorem coordinate_lift {K : SSet.{0}} (f : ∀ i, K ⟶ terms E i) (i : I) :
    lift E f ≫ coordinate E i = f i :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

theorem coordinates_ext {K : SSet.{0}} {u v : K ⟶ tuples E}
    (e : ∀ i, u ≫ coordinate E i = v ≫ coordinate E i) : u = v :=
  SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun t => funext fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (e i) k) t

def limiting : IsLimit (Fan.mk (tuples E) (coordinate E)) :=
  Fan.IsLimit.mk _ (fun s => lift E s.proj) (fun s => coordinate_lift E s.proj)
    (fun s _ h => coordinates_ext E fun i => (h i).trans (coordinate_lift E s.proj i).symm)

def iso : tuples E ≅ ∏ᶜ terms E :=
  (limiting E).conePointUniqueUpToIso (productIsProduct _)

theorem projection (i : I) : (iso E).hom ≫ Pi.π (terms E) i = coordinate E i :=
  (limiting E).conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨i⟩

end DerivedProducts
end
end WeakUnits.Geometry.KanQuillen.Sections
