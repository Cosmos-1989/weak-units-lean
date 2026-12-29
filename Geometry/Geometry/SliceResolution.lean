module
public import Geometry.SliceOfSpaces

@[expose] public section

/-! # Functorial resolution of every object of the slice by a Kan family -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections
open Theta.Bisimplex.Total
variable {A B E S K L : Pasting.Simp}

local instance modelForSliceResolution : ModelCategory SSet.{0} := model
variable {X Y Z : Over (diagram S)}

def square (f : X ⟶ Y) : Arrow.mk X.hom ⟶ Arrow.mk Y.hom :=
  Arrow.homMk f.left (𝟙 _) (by simp)

abbrev resolved (X : Over (diagram S)) := factor.Z.obj (Arrow.mk X.hom)
abbrev proj (X : Over (diagram S)) := factor.p.app (Arrow.mk X.hom)
abbrev start (X : Over (diagram S)) := factor.i.app (Arrow.mk X.hom)
abbrev push (f : X ⟶ Y) := factor.Z.map (square f)

theorem proj_natural (f : X ⟶ Y) : push f ≫ proj Y = proj X :=
  (factor.p.naturality (square f)).trans (Category.comp_id _)

theorem start_natural (f : X ⟶ Y) : f.left ≫ start Y = start X ≫ push f :=
  factor.i.naturality (square f)

theorem push_weak (f : X ⟶ Y) (h : WeakEquivalence f.left) : WeakEquivalence (push f) := by
  have i : WeakEquivalence (start X) := factor_weak _
  have j : WeakEquivalence (start Y) := factor_weak _
  exact weakEquivalence_of_precomp_of_fac (start_natural f).symm

def resolve (X : Over (diagram S)) : Bundle S :=
  ⟨fromSet (resolved X),extract (proj X),(criterion _).mp (factor_fibration _)⟩

def resolveMap (f : X ⟶ Y) : (resolve X).Hom (resolve Y) :=
  ⟨extract (push f),congrArg extract (proj_natural f)⟩

def resolution (S : Pasting.Simp) : Ordinary.RelFun (slice S) (bundles S) where
  obj := resolve
  map := resolveMap
  one X := Subtype.ext (congrArg extract (factor.Z.map_id (Arrow.mk X.hom)))
  mul f g := Subtype.ext (congrArg extract (factor.Z.map_comp (square f) (square g)))
  weak f h := (bundle_weak _).mpr ((Small.weak_map _).mp ((weak _).mp (push_weak f h)))

end Sections
end
end WeakUnits.Geometry.KanQuillen
