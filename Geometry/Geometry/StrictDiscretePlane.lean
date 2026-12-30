module
public import Geometry.StrictAntichainCells
public import WeakUnits.ExpandedPlaneProducts

@[expose] public section

/-! # The positive plane of actual three-cells with discrete event order -/
namespace WeakUnits.Geometry.Subdivision.StrictHistories
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Rewriting.Computad Rewriting.Computad.Occurrences
open WeakUnits.Geometry.Occurrence
open Rewriting (planeBook spaceBook)
open Words Orders Factorizations
noncomputable section
variable (P : Globes.Internal.Computad) (a : (Globes.cells 3 3).obj P.T)

open Theta.Strings Theta.Collapse.Wreath

theorem across (p q r : P.C.barPlane.Globe₂) :
    Globes.axis₀ 2 P.T (letters P p).val (letters P q).val (letters P r).val ↔
      Triangle (C := theta 1) P.C.barPlane.nerve₂ inner₁ p q r := P.bar_row p q r

theorem along (p q r : P.C.barPlane.Globe₂) :
    Globes.axis₁ 1 P.T (letters P p).val (letters P q).val (letters P r).val ↔
      Triangle (C := base) (homs (C := theta 1) P.C.barPlane.nerve₂) () p q r := P.bar_column p q r

theorem paths (p q : P.C.barPlane.Globe₂) :
    Globes.pathSide P.T true (letters P p).val = Globes.pathSide P.T false (letters P q).val ↔
      p.src = q.src ∧ p.principal.val.dst = q.principal.val.src := P.bar_meeting p q

/-- The same one-skeleton with the two classes of letters, and both
composition graphs, including reflection of definedness. -/
theorem lemma_3_4 :
    FreeExtension faces₁ P.C.first.inc P.C.first.generator
      (fun i e => if e then P.C.graph.dst i else P.C.graph.src i) ∧
    FreeExtension (L := P.C.one) faces₂ P.C.barPlane.second.inc P.C.barPlane.letter₂
      P.C.barPlane.box_end ∧
    ∃ F : P.C.barPlane.Globe₂ ≃ Antichains P,
      (∀ i : P.I, (F (P.C.barPlane.letter₂ (.inr i))).val =
        Globes.topIdentity 2 P.T ((Globes.cells 3 2).map P.k (P.s i))) ∧
      (∀ z : P.J, (F (P.C.barPlane.letter₂ (.inl z))).val = P.u z) ∧
      (∀ p q r, Globes.axis₀ 2 P.T (F p).val (F q).val (F r).val ↔
        Triangle (C := theta 1) P.C.barPlane.nerve₂ inner₁ p q r) ∧
      (∀ p q r, Globes.axis₁ 1 P.T (F p).val (F q).val (F r).val ↔
        Triangle (C := base) (homs (C := theta 1) P.C.barPlane.nerve₂) () p q r) :=
  ⟨P.C.free_first,P.C.lemma_3_4.2.1,letters P,old_generator P,new_generator P,
    across P,along P⟩

end
end WeakUnits.Geometry.Subdivision.StrictHistories
