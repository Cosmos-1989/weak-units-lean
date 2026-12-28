module
public import Geometry.ExactImageArrows
public import Geometry.CorollaryOverGrid

@[expose] public section

/-! # Cellwise DK equivalences detected by the chosen localization -/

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
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Cells.Native.CellModel
open Ordinary.Relative (Saturated)
variable [Cells.Native.J.UpToFour n]

abbrev cellRealization (n : ℕ) [Cells.Native.J.UpToFour n] :
    RelFun (CellModel.source n) (Sites.thetaModels n) :=
  CellModel.toGlobular.follow (Sites.realize n)

theorem detects_cells (n : ℕ) [Cells.Native.J.UpToFour n] :
    Tamsamani.DetectsWeak (CellModel.toGlobular (n := n)) :=
  fun {_ Y} f => Tower.Strict.dk_cells (CellModel.recursive Y) f.read

theorem exact_cells (n : ℕ) [Cells.Native.J.UpToFour n] :
    ExactMarks (CellModel.source n) :=
  exact_marks (Saturated.of_detects (saturated_strict n) _ (detects_cells n))

theorem cell_criterion {U V : CellModel.Model n} (f : CellModel.Arrow U V) :
    f.read.cellDK ↔ ∃ g, Sites.Inverse ((cellRealization n).map f).hom g :=
  ((detects_cells n f).symm.trans
    (Sites.realization_criterion (n := n) (X := CellModel.toModel U)
      (Y := CellModel.toModel V) (CellModel.toArrow f)))

theorem cell_localization {Z : SSet.{1}} {k : original (CellModel.source n) ⟶ Z}
    (h : IsLocalization (marked (CellModel.source n)) k)
    {U V : CellModel.Model n} (f : CellModel.Arrow U V) :
    f.read.cellDK ↔ Joyal.IsoEdge (X := Z)
      (k.app (op ⦋1⦌) (ComposableArrows.mk₁ (C := Base (CellModel.source n))
        (f : (⟨U⟩ : Base (CellModel.source n)) ⟶ ⟨V⟩))) :=
  ExactMarks.edge (C := CellModel.source n) (i := k)
    (a := (⟨U⟩ : Base (CellModel.source n))) (b := (⟨V⟩ : Base (CellModel.source n)))
    (exact_cells n) h f

end
end WeakUnits.Geometry.Localization
