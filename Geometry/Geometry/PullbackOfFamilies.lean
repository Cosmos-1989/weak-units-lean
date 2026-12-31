module
public import Geometry.WreathProjectionSpaces

@[expose] public section

/-! # Pointwise trivial projections are preserved by a natural pullback -/
namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Limits
noncomputable section
universe u v
variable {I : Theta.Cat} {J : Type u} [Category.{v} J]
variable {X L M R : J ⥤ Full I}
def Projects (p : M ⟶ L) : Prop :=
  ∀ j t, Small.Trivial ((p.app j).app t)

theorem Projects.weak {p : M ⟶ L} (h : Projects p) (j : J) :
    pointwise I (p.app j) := by
  let := KanQuillen.model
  exact fun t => (KanQuillen.weak _).mp
    ((KanQuillen.acyclic_fibration_iff _).mpr (h j t)).2

theorem Projects.baseChange {p : M ⟶ L} (h : Projects p) (u : X ⟶ L) :
    Projects (pullback.fst u p) := by
  intro j t
  have a := (IsPullback.of_hasPullback u p).map ((evaluation J (Full I)).obj j)
  have b := a.map ((evaluation (Sites.Shape I)ᵒᵖ SSet.{0}).obj t)
  exact MorphismProperty.of_isPullback (P := Small.Trivial) b.flip (h j t)

end
end WeakUnits.Geometry.Sites.Presented
