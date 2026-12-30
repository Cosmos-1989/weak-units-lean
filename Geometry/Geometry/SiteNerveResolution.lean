module
public import Geometry.NerveAbsoluteDerivation
public import Geometry.AllPositivePresheaves
public import Geometry.DerivedRectangleTheorem
public import Geometry.DerivedLeftTheorem

@[expose] public section

/-! # Relative categories for extension along the rectangular and positive inclusions -/
namespace WeakUnits.Geometry.Sites.SiteKan.Quasi
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive
open Categories (Base)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)
open WeakUnits.Geometry.Localization.Derived (Preserves descend raw)
open scoped WeakUnits.Geometry.Sites.PureAmbient
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W)
abbrev presheaves (W : Wide C) := PureAmbient.diagrams W

def fullSite (C : Theta.Cat) : Ordinary.Relative.{1,0} where
  toCategory := Categories.read (Full C)
  weak f := pointwise C f

theorem compose {X Y Z : Full C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : pointwise C f) (v : pointwise C g) : pointwise C (f ≫ g) :=
  (pointwise_test _).mpr fun i =>
    Pasting.KanTest.comp ((pointwise_test _).mp u i) ((pointwise_test _).mp v i)

scoped instance mult (C : Theta.Cat) : (Categories.weak (fullSite C)).IsMultiplicative where
  id_mem X := (pointwise_test (𝟙 (show Full C from X.val))).mpr fun _ =>
    Pasting.KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩
  comp_mem {X Y Z} f g u v :=
    compose (C := C) (X := X.val) (Y := Y.val) (Z := Z.val) f g u v

def lift (F : PositiveDiagram V ⥤ PositiveDiagram W) :
    Base (presheaves V) ⥤ Base (presheaves W) where
  obj x := ⟨F.obj x.val⟩
  map f := F.map f
  map_id x := F.map_id x.val
  map_comp f g := F.map_comp f g

def resolve (V : Wide D) : Base (presheaves V) ⥤ Base (presheaves V) :=
  lift (Inert.resolve V)

def resolveUnit (V : Wide D) : 𝟭 _ ⟶ resolve V where
  app x := (Inert.unit V).app x.val
  naturality _ _ f := (Inert.unit V).naturality f

theorem unit_weak (x : Base (presheaves V)) :
    Categories.weak (presheaves V) ((resolveUnit V).app x) :=
  Inert.unit_weak x.val

theorem preserves (F : PositiveDiagram V ⥤ PositiveDiagram W)
    (h : ∀ ⦃X Y : PositiveDiagram V⦄ (f : X ⟶ Y), weak V f → weak W (F.map f)) :
    Preserves (lift F) :=
  fun {_ _} f u => (weak_iff _).mp (h f ((weak_iff _).mpr u))

end
end WeakUnits.Geometry.Sites.SiteKan.Quasi
