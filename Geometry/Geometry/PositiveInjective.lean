module
public import Geometry.EmptyAtTerminal

@[expose] public section

/-! # Preservation of injective fibrancy with no condition on the indexing category -/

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

theorem on_site_mono (p : Change R S) (m : ∀ a t n, Function.Injective (@((p.val a).val t).app n)) :
    Mono (restrictMap p) := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun a =>
    (NatTrans.mono_iff_mono_app _).mpr fun t =>
      (NatTrans.mono_iff_mono_app _).mpr fun k =>
        (mono_iff_injective _).mpr ?_
  exact m a (some t.unop) k.unop.len

theorem on_site_weak (p : Change R S) (w : ∀ a t, Pasting.KanTest ((p.val a).val t))
    (a : J) (t : (Pos W)ᵒᵖ) : Small.weak (((restrictMap p).app a).app t) :=
  (Small.weak_iff _).mpr (w a (some t.unop))

theorem PositiveFibrant.injective (h : PositiveFibrant T) : Theta.Indexed.Injective (extend T) := by
  intro R S p m w f
  have k (a : J) (t : (Augmented.cat W).Obj) : Pasting.KanTest ((p.val a).val t) := Pasting.KanTest.of_extension (m a t) (w a t)
  have e := empty_source f
  obtain ⟨g,d⟩ := h (restrictMap p) (on_site_mono p m) (on_site_weak p k) (onSite f)
  refine ⟨liftAway (empty_target p e k) g,?_⟩
  rintro a (_|t) n s
  · exact (e a n s).elim
  exact congrArg (fun u : (restrictIndex R).obj a ⟶ T.obj a =>
    ((readPositiveMap u).val t).app (m := n) s) (NatTrans.congr_app d a)

theorem PositiveFibrant.value (h : PositiveFibrant T) (a : J) :
    InjectiveFibrant ((extend T).obj a) :=
  Theta.Indexed.JointSite.Free.at_index h.injective a

end
end WeakUnits.Geometry.Sites.Diagrams
