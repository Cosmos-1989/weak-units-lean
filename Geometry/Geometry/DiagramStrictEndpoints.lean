module
public import Geometry.StableDiagramPrisms

@[expose] public section

/-! # The natural endpoints are composites with the two original labelled diagrams -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Positive.PureSite Theta.Positive.PureSite.Extension
open Theta.Indexed (Action Parts StrictAction Span Preserves₁ Preserves₂ Preserves₃ Sides)
open Theta.Indexed.Action (Factors)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
variable {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Theta.Indexed (View)
variable {D : J → Four.{0}} {M : StrictAction (J := Index J) D} {B : Sides (extend T)}

theorem noFormal (M : StrictAction (J := Index J) D) :
    EmptyAt (discreteData (View.height₄.source M)) := fun _ _ t => nomatch t

abbrev original (B : Sides (extend T)) (j : Fin 2) :
    nerve (View.height₄.source (B.side j)) ⟶ T :=
  endpoint (noFormal _) (B.labelled j).label

def composites (P : Theta.Indexed.Span B M) (j : Fin 2) :
    nerve (View.height₄.source M) ⟶ T :=
  along (View.height₄.proj (P.leg j)) ≫ original B j

theorem atLeg (P : Theta.Indexed.Span B M) (j : Fin 2) :
    endpoint (noFormal M) (T := T) (legEnds P j) = composites P j := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

open Categories (Base)
theorem recover {A : Fin 2 → J ⥤ Base Algebraic.source} (p : ∀ j, Diagrams.pureNerve (A j) ⟶ T)
    (j : Fin 2) : original (paired A p) j = p j :=
  (pureLabels _ (no_auxiliary_value (A j)) T).symm_apply_apply (p j)

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
