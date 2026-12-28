module
public import Geometry.PureDiagramArrows
public import Geometry.PositiveIndices
public import Geometry.PresheafRepresentation

@[expose] public section

/-! # Presenting the pure target on the unaugmented category of pure shapes -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

def pureInclusion (n : ℕ) : Pos (PureSite.arrows n) ⥤ Sites.Shape (theta n) :=
  Sites.index (PureSite.incl n) ⋙ Sites.inclusion (site n)

abbrev restrictFull {n : ℕ} (X : Full (theta n)) : PositiveDiagram (PureSite.arrows n) :=
  (pureInclusion n).op ⋙ X

/-- Objectwise comparison on the genuine shapes. No condition at an
auxiliary shape and no strict lift of a transition are part of the data. -/
structure ObjectPresentation {n : ℕ} (Z : PositiveDiagram (PureSite.arrows n)) where
  model : Full (theta n)
  complete : Complete model
  top : Truncated model
  map : restrictFull model ⟶ Z
  weak : ∀ t, Small.weak (map.app t)

variable {n : ℕ} {T : J ⥤ PositiveDiagram (PureSite.arrows n)}

def ObjectPresentation.toPresentation (h : PositiveFibrant T) {x : J}
    (u : ObjectPresentation (T.obj x)) :
    Presents (Sites.read u.model) ((extend T).obj x) where
  fibrant := h.value x
  compare := Augmented.map (readPositiveMap u.map)
  equivalence t :=
    Pasting.KanTest.detect ((Small.weak_iff _).mp (u.weak (op t)))
      (Site.object_kan ((Sites.fibrant_iff _).mp u.complete.1) t.val)
      (Site.object_kan (h.value x) (some t))

theorem presents_each {T : J ⥤ PositiveDiagram (PureSite.arrows 4)} (h : PositiveFibrant T)
    (u : ∀ x, ObjectPresentation (T.obj x)) : Cells.Algebraic.PresentsEach (extend T) :=
  fun x => ⟨Sites.read (u x).model,(complete_iff _).mp (u x).complete,
    (truncated_iff _).mp (u x).top,⟨(u x).toPresentation h⟩⟩

end
end WeakUnits.Geometry.Sites.Diagrams
