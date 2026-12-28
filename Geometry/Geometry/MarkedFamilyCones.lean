module
public import Geometry.StrictCylinderFunctor
public import WeakUnits.MarkedFamilyLimits

@[expose] public section

/-! # Coproducts and products of arbitrary small families of marked positive diagrams -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Family
variable (F : I → PositiveDiagram n)

abbrev tags (i : I) := (F i).marking
abbrev union : PositiveDiagram n := ⟨_,Assembly.marks (tags F)⟩
abbrev tuple : PositiveDiagram n := ⟨_,productMarks (tags F)⟩

def inj (i : I) : F i ⟶ union F := Coproduct.injection (tags F) i
def proj (i : I) : tuple F ⟶ F i := Product.projection (tags F) i

def isSum : IsColimit (Cofan.mk (union F) (inj F)) :=
  Cofan.IsColimit.mk _ (fun t => Coproduct.desc (tags F) (M := t.pt.marking) t.inj)
    (fun _ i => Coproduct.injection_desc _ _ i)
    (fun t m h => Coproduct.ext (tags F) (M := t.pt.marking)
      (u := m) (v := Coproduct.desc (tags F) t.inj)
      (fun i => (h i).trans (Coproduct.injection_desc _ _ i).symm))

def isProduct : IsLimit (Fan.mk (tuple F) (proj F)) :=
  Fan.IsLimit.mk _ (fun t => Product.lift (tags F) (M := t.pt.marking) t.proj)
    (fun _ i => Product.lift_projection _ _ i)
    (fun t m h => Product.ext (tags F) (M := t.pt.marking)
      (u := m) (v := Product.lift (tags F) t.proj)
      (fun i => (h i).trans (Product.lift_projection _ _ i).symm))

end Family

end
end WeakUnits.Geometry.Sites.MarkedCompletion
