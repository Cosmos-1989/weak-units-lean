module
public import Geometry.FullTargetUnit
public import Geometry.ChosenWords
public import Geometry.ExactLocalization

@[expose] public section

/-! # The exact weak arrows after inclusion in an unrestricted localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

variable {a b : Base C}

theorem ExactMarks.chosen (h : ExactMarks C) (k : IsLocalization (marked C) i)
    (f : a ⟶ b) : weak C f ↔ IsIso ((chosenHo i).map f) := by
  have := chosen_equivalence k
  rw [h.words, ← chosen_factor k, CategoryTheory.Functor.comp_map]
  exact (isIso_iff_of_reflects_iso _ (chosenWords k)).symm

theorem ExactMarks.edge (h : ExactMarks C) (k : IsLocalization (marked C) i)
    (f : a ⟶ b) :
    weak C f ↔ Joyal.IsoEdge (X := X) (i.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  (h.chosen k f).trans (Joyal.isIso_iff ((CategoryTheory.nerve.edgeMk f).map i))

theorem ExactMarks.coherent_in (h : ExactMarks C) (k : IsLocalization (marked C) i)
    (f : a ⟶ b) :
    weak C f ↔ ∃ t : SSet.coherentIso ⟶ X,
      t.app _ SSet.coherentIso.hom.edge = i.app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  let _ := k.target
  exact (h.chosen k f).trans (Joyal.coherent_iff ((CategoryTheory.nerve.edgeMk f).map i))

omit [(weak D).IsMultiplicative] in
theorem LocalizesInto.edge (d : LocalizesInto F P) (h : ExactMarks C)
    (k : IsLocalization (marked D) j) (f : a ⟶ b) :
    weak C f ↔ Joyal.IsoEdge (X := Y)
      ((originalMap F ≫ j).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let _ := k.target
  obtain ⟨s,⟨l,e⟩,_⟩ := d k
  rw [← e,h.edge l f]
  exact ⟨fun v => v.map (forgetProperty j P),
    fun v => Joyal.Image.full_iso (P := RepresentsProperty j P)
      (s.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) v⟩

omit [(weak D).IsMultiplicative] in
theorem LocalizesInto.realized_edge (d : LocalizesInto F P) (h : ExactMarks C)
    (k : IsLocalization (marked D) j) (f : a ⟶ b) :
    weak C f ↔ Joyal.IsoEdge (X := Y) (j.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((localizer F).functor.map f))) := by
  have e := d.edge h k f
  rw [NatTrans.comp_app] at e
  exact e.trans (iff_of_eq (congrArg (fun z => Joyal.IsoEdge (X := Y)
      (j.app (op ⦋1⦌) z)) (CategoryTheory.nerveMap_app_mk₁ (localizer F).functor f)))

end
end WeakUnits.Geometry.Localization
