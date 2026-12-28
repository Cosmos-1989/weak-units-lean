module
public import Geometry.WeakSpanPrism

@[expose] public section

/-! # The diagram span with strict components, DK tests and prescribed cylinder realization -/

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

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}

open Ordinary (Relative RelFun)
open Rewriting.Construction.Tower.Replacement (withHoms)

open Categories (weak)
open WeakUnits.Geometry.Localization (original marked exact_cells)
open WeakUnits.Geometry.Localization.ByCylinders (value realize detect)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open SimplicialHo (Related)
variable {A : Fin 2 → J ⥤ Base cellSource}

def cellNerve (A : J ⥤ Base cellSource) := pureNerve (unpack A)

def StrictLeg (M A : J ⥤ Base cellSource) (s : M ⟶ A) : Prop :=
  ∀ x, weak cellSource (s.app x) ∧
    pointwise _ ((WeakUnits.Geometry.Localization.ByCylinders.realize 4).map (a := (M.obj x).val) (b := (A.obj x).val) (s.app x)).hom

/-- No marking of the small index has been chosen. The same middle
diagram preserves each class of arrows preserved by either side. -/
def StrictSpan (A : Fin 2 → J ⥤ Base cellSource) : Prop :=
  ∃ M : J ⥤ Base cellSource, ∀ j, ∃ s : M ⟶ A j,
    StrictLeg M (A j) s ∧
      ∀ {x y : J} (f : x ⟶ y), weak cellSource (M.map f) ↔ weak cellSource ((A j).map f)

theorem strict_iff : StrictSpan A ↔ WeakSpan A := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M,fun j => ?_⟩
    obtain ⟨s,d,_⟩ := h j
    exact ⟨s,fun x => (d x).1⟩
  rintro ⟨M,h⟩
  refine ⟨M,fun j => ?_⟩
  obtain ⟨s,e⟩ := h j
  have leg : WeakLeg M (A j) := ⟨s,e⟩
  exact ⟨s,fun x => ⟨e x,(WeakUnits.Geometry.Localization.ByCylinders.realize 4).weak _ (e x)⟩,fun f => leg.detects (exact_cells 4) f⟩

theorem strict_span (p : ∀ j, cellNerve (A j) ⟶ Y) (h : PositiveFibrant Y)
    (u : ∀ _ : Fin 2, ∀ x, ObjectPresentation (Y.obj x))
    (c : ∀ j, Compares h (p j) (u j)) :
    Geometry.NaturalFamilies (paired (fun j => unpack (A j)) p) ∧ StrictSpan A := by
  obtain ⟨k,e⟩ := different_models (fun j => unpack (A j)) p h u c
  exact ⟨k,strict_iff.mpr (unpack_span e)⟩

end
end WeakUnits.Geometry.Sites.Diagrams
