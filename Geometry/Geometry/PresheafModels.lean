module
public import Geometry.InjectiveDiagrams
public import Geometry.OrdinaryCategories
public import WeakUnits.TransportDiagramInverses
public import WeakUnits.FoldedRelative

@[expose] public section

/-! # Full relative subcategories of Mathlib simplicial presheaves -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

variable {F G H : Full C}

open Ordinary (Relative RelFun DiagramInverses)
open Theta.Positive.Rect.Multi (diagrams)
open Rezk.Kan (RelativeIso)
open ObjectProperty (homMk)
variable {P : ObjectProperty (Full C)} {p : Pre C → Prop}

def models (P : ObjectProperty (Full C)) : Relative.{1,0} where
  toCategory := Categories.read P.FullSubcategory
  weak f := pointwise C f.hom

theorem laws (P : ObjectProperty (Full C)) : Rezk.WeakLaws (models P) where
  compose u v i := (Small.weak_iff _).mpr
    (Pasting.KanTest.comp ((Small.weak_iff _).mp (u i)) ((Small.weak_iff _).mp (v i)))
  cancel v w i := (Small.weak_iff _).mpr
    (Pasting.KanTest.cancel_right ((Small.weak_iff _).mp (v i)) ((Small.weak_iff _).mp (w i)))

theorem identities (P : ObjectProperty (Full C)) : Rezk.Kan.MG.Ids (models P) :=
  fun _ _ => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Small.equivalence.mp (Small.iso (Iso.refl _))))

/-- A comparison of two descriptions of the objects. Morphisms and
weak equivalences are determined by the two ambient categories. -/
structure Describes (P : ObjectProperty (Full C)) (p : Pre C → Prop) : Prop where
  objects : ∀ F, P F ↔ p (read F)
  fibrant : ∀ {F}, P F → Fibrant F

namespace Describes
variable (d : Describes P p)

def write : RelFun (diagrams p) (models P) where
  obj X := ⟨simplicial X.val,(d.objects _).mpr X.property⟩
  map f := homMk (transform f)
  one _ := rfl
  mul _ _ := rfl
  weak _ h i := (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv (h i.unop))

def parse : RelFun (models P) (diagrams p) where
  obj F := ⟨read F.obj,(d.objects _).mp F.property⟩
  map f := readMap f.hom
  one _ := rfl
  mul _ _ := rfl
  weak {F G} f := (pointwise_fibrant f.hom (d.fibrant F.property) (d.fibrant G.property)).mp

theorem left : d.write.follow d.parse = RelFun.identity (diagrams p) := rfl

theorem object_right (F : (models P).Obj) : d.write.obj (d.parse.obj F) = F :=
  ObjectProperty.FullSubcategory.ext (rebuild F.obj)

theorem relative_iso : RelativeIso d.write where
  injective := Function.LeftInverse.injective (g := d.parse.obj) (fun _ => rfl)
  surjective F := ⟨_,d.object_right F⟩
  faithful {_ _} _ _ e := congrArg d.parse.map e
  full {X Y} f := ⟨readMap f.hom,ObjectProperty.hom_ext _
    ((transformations X.val Y.val).apply_symm_apply f.hom)⟩
  reflects _ h := d.parse.weak _ h

theorem right : d.parse.follow d.write = RelFun.identity (models P) := by
  have e : d.parse = d.relative_iso.inverse := by
    have t := congrArg (fun f => f.follow d.parse) d.relative_iso.inv_forward
    exact t.symm
  rw [e,d.relative_iso.inv_forward]

theorem diagrams_inverse : DiagramInverses d.write d.parse := by
  unfold DiagramInverses
  rw [d.left,d.right]
  exact ⟨fun _ _ => .refl _,.refl _⟩

end Describes

end Sites

end
end WeakUnits.Geometry
