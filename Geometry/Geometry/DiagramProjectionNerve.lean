module
public import Geometry.StrictActionFunctors

@[expose] public section

/-! # Both endpoint maps as whiskered natural transformations of pure nerves -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source StrictAction Projection Sides View Preserves₁ Preserves₂ Preserves₃)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Categories (Base)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {D E : J → Four.{0}}
def nerve : Raw ⥤ Pure where
  obj x := Prescribed.plain x.val
  map f := Prescribed.action (on₄ f)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem on_diagram (M : StrictAction (J := Index J) D) :
    Families.nerve (J := J) (View.height₄.source M) = diagram M ⋙ nerve := rfl

theorem on_target (A : J ⥤ Base Algebraic.source) :
    Diagrams.pureNerve A = (A ⋙ forget) ⋙ nerve := rfl

variable (A : Fin 2 → J ⥤ Base Algebraic.source)
    (p : ∀ j, Diagrams.pureNerve (A j) ⟶ T)
    (M : StrictAction (J := Index J) D)
    (q : ∀ j, diagram M ⟶ (A j ⋙ forget))

def as_span : Theta.Indexed.Span (paired A p) M where
  leg j := projections M (side (A j)) (q j)

def ends (j : Fin 2) : diagram M ⋙ nerve ⟶ T :=
  CategoryTheory.Functor.whiskerRight (q j) nerve ≫ p j

theorem on_ends (j : Fin 2) :
    Families.composites (J := J) (as_span A p M q) j = ends A p M q j := by
  unfold Families.composites
  rw [Families.recover p]
  rfl

end
end WeakUnits.Geometry.Sites.Diagrams.Free
