module
public import Geometry.PositiveRestriction

@[expose] public section

/-! # Fibrancy of the restriction of a jointly injective diagram -/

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

variable {A B : J ⥤ PositiveDiagram W}

theorem extend_weak (i : A ⟶ B) (h : ∀ x t, Small.weak ((i.app x).app t))
    (x : J) (t : (Augmented.cat W).Obj) :
    Pasting.KanTest (((extendMap i).val x).val t) := by
  cases t with
  | none =>
    exact Pasting.KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩
  | some t => exact (Small.weak_iff _).mp (h x (op t))

theorem restrict_fibrant (h : Theta.Indexed.Injective R) : PositiveFibrant (restrictIndex R) := by
  intro A B i m w f
  obtain ⟨g,k⟩ := h (extendMap i) (extend_mono i)
    (fun x t => Pasting.KanTest.vertical (extend_weak i w x t) (extend_mono i x t))
    (outOfExtension f)
  exact ⟨intoRestriction g,NatTrans.ext (funext fun x => (positiveHom _ _).symm.injective
    (Mor.ext fun t _ s => k x (some t) _ s))⟩

theorem extend_iff : Theta.Indexed.Injective (extend T) ↔ PositiveFibrant T := by
  refine ⟨fun h => ?_,PositiveFibrant.injective⟩
  intro A B i m w f
  obtain ⟨g,k⟩ := h (extendMap i) (extend_mono i)
    (fun x t => Pasting.KanTest.vertical (extend_weak i w x t) (extend_mono i x t))
    (extendMap f)
  refine ⟨?_,?_⟩
  · exact { app := fun x => positiveHom _ _ (Augmented.forgetMap (g.val x))
            naturality := fun _ _ f => (positiveHom _ _).symm.injective
              (Mor.ext fun t _ z => g.natural (x := some t) f z) }
  exact NatTrans.ext (funext fun x => (positiveHom _ _).symm.injective
    (Mor.ext fun t _ s => k x (some t) _ s))

end
end WeakUnits.Geometry.Sites.Diagrams
