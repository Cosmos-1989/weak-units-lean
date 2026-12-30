module
public import Geometry.PresentationOrdinaryColimit

@[expose] public section

/-! # The actual Yoneda diagram on the unpunctured pure presentation category -/
namespace WeakUnits.Geometry.Sites.PresentationColimits
open CategoryTheory Opposite Limits
noncomputable section
open Theta Theta.Site Theta.Attachment
open CollapseQuotient (Presheaves data)
open FullComparison (asFunctor)
variable {C : Theta.Cat} {P Q : SetPre C} {B D : Part P}
open Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term
variable {n : ℕ} {M : SetPre (siteCat n)} {p : Cell M} (A : Step p)

abbrev OverTerm (p : Cell M) := Categories.Object (allPresentations p)

def fullEquivalence : OverTerm p ≌ Index A.smaller where
  functor := Categories.functor A.fullIndex
  inverse := Categories.functor A.fullRead
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

def termSource (p : Cell M) : OverTerm p ⥤ Shape (siteCat n) where
  obj i := i.val.src
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev termShapes (p : Cell M) := termSource p ⋙ CategoryTheory.yoneda

def termCocone : Cocone (termShapes p) :=
  (collected A.smaller).whisker (fullEquivalence A).functor

def termColimit : IsColimit (termCocone A) :=
  (totalColimit _).whiskerEquivalence (fullEquivalence A)

def initialGlobe : IsInitial (⟨apex p⟩ : OverTerm p) :=
  IsInitial.ofUniqueHom (fun i => Term.root i.val) (fun i f => root_unique i.val f)

theorem positive {i j : OverTerm p} (f : i ⟶ j) :
    (system n).active ((termSource p).map f) := f.property.1

end
end WeakUnits.Geometry.Sites.PresentationColimits
