module
public import Geometry.IndexedFibrant
public import Geometry.IndexedLabels
public import Geometry.PositiveDiagrams

@[expose] public section

/-! # Diagrams on the actual positive site and extension by the empty set -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive
variable {W : Wide I} {R S : Target (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W}

def extend (T : J ⥤ PositiveDiagram W) : Target (Index J) (Augmented.cat W) where
  obj x := Augmented.presheaf (readPositive (T.obj x))
  res f := Augmented.map (readPositiveMap (T.map f))
  one := by
    rintro a (_|t) n z
    · cases z
    exact congrArg (fun u => ((readPositiveMap u).val t).app (m := n) z) (T.map_id a)
  mul := by
    rintro x y b (_|t) n i j z
    · cases z
    exact congrArg (fun u => ((readPositiveMap u).val t).app (m := n) z) (T.map_comp j i).symm

def restrictIndex (R : Target (Index J) (Augmented.cat W)) : J ⥤ PositiveDiagram W where
  obj x := positive (Augmented.forget (R.obj x))
  map f := positiveHom _ _ (Augmented.forgetMap (R.res f))
  map_id _ := (positiveHom _ _).symm.injective
    (Mor.ext fun u _ z => R.one (x := some u) z)
  map_comp f g := (positiveHom _ _).symm.injective
    (Mor.ext fun u _ z => (R.mul (x := some u) g f z).symm)

def restrictMap (p : Change R S) : restrictIndex R ⟶ restrictIndex S where
  app x := positiveHom _ _ (Augmented.forgetMap (p.val x))
  naturality _ _ f := (positiveHom _ _).symm.injective
    (Mor.ext fun u _ z => p.natural (x := some u) f z)

def onSite (p : Change R (extend T)) : restrictIndex R ⟶ T where
  app x := positiveHom _ _ (Augmented.forgetMap (p.val x))
  naturality _ _ f := (positiveHom _ _).symm.injective
    (Mor.ext fun u _ z => p.natural (x := some u) f z)

def PositiveFibrant (T : J ⥤ PositiveDiagram W) : Prop :=
  ∀ {A B : J ⥤ PositiveDiagram W} (i : A ⟶ B), Mono i →
    (∀ x t, Small.weak ((i.app x).app t)) →
    ∀ f : A ⟶ T, ∃ g : B ⟶ T, i ≫ g = f

end
end WeakUnits.Geometry.Sites.Diagrams
