module
public import Geometry.ExactProperParts
public import Geometry.PurePresentationColimit
public import WeakUnits.PairPathObstruction

@[expose] public section

/-! # The two ordinary colimits on pure presentations and their canonical monomorphism -/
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

abbrev termParts :=
  (fullEquivalence A).functor ⋙ ProperParts.diagram (system n) A.smaller A.smaller A.proper_piece

def termBoundary : Cocone (termParts A) :=
  (ProperParts.cocone _ _ _ A.proper_piece).whisker (fullEquivalence A).functor

def termBoundaryColimit : IsColimit (termBoundary A) :=
  (ProperParts.colimit _ _ _ A.proper_piece).whiskerEquivalence (fullEquivalence A)

def termInclusion : termParts A ⟶ termShapes p :=
  Functor.whiskerLeft (fullEquivalence A).functor
    (ProperParts.toShapes _ _ _ A.proper_piece)

theorem inclusion_app (i : OverTerm p) :
    (termInclusion A).app i = (ProperFaces.J (system n) i.val.src).ι :=
  ProperParts.leg _ _ _ A.proper_piece _

theorem transition {i j : OverTerm p} (u : i ⟶ j) :
    (termParts A).map u ≫ (ProperFaces.J (system n) j.val.src).ι =
      (ProperFaces.J (system n) i.val.src).ι ≫ (termShapes p).map u := by
  rw [← inclusion_app A,← inclusion_app A]
  exact (termInclusion A).naturality u

def pairMap : asFunctor A.boundaryPart.asPre ⟶ asFunctor A.collected :=
  (termBoundaryColimit A).desc ((Cocone.precompose (termInclusion A)).obj (termCocone A))

theorem induced_map : pairMap A = write A.boundaryPart.embed := by
  symm
  exact (termBoundaryColimit A).uniq
    ((Cocone.precompose (termInclusion A)).obj (termCocone A))
    (write A.boundaryPart.embed) (fun _ => rfl)

theorem mono_pair : Mono (pairMap A) := by
  rw [induced_map]
  exact (comparison_eq A.smaller A.smaller) ▸ monic A.smaller A.smaller

end
end WeakUnits.Geometry.Sites.PresentationColimits
