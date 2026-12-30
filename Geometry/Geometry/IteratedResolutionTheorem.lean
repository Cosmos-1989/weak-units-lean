module
public import Geometry.MultisimplicialSpans
public import Geometry.IteratedTamsamaniTheorem
public import WeakUnits.FoldedDiagramResolutions

@[expose] public section

/-! # Resolving diagrams of iterated Tamsamani objects by actual multisimplicial spaces -/
namespace WeakUnits.Geometry.Multi.Resolution
open CategoryTheory Opposite
open scoped Simplicial
open Ordinary (Relative RelFun Change Zigzag)
open Localization.Wreath.Resolution (Family folded_families)
noncomputable section
universe i j
variable {n : ℕ} {I : Relative.{i,j}}
open Iteration.Iterated (Level stages)

variable (T : Level n)
theorem dual : Ordinary.DiagramInverses T.components T.realize :=
  (Global.reverse n).comp T.grid_reverse

theorem relative_diagrams :
    Common (T.components.follow T.realize) (.identity _) ∧
    (∀ A B : RelFun I T.relative, Zigzag A B ↔ Common (A.follow T.realize) (B.follow T.realize)) ∧
    (∀ X Y : RelFun I (complete n), Common X Y ↔ Zigzag (X.follow T.components) (Y.follow T.components)) ∧
    ∀ (A : RelFun I T.relative) (X : RelFun I (complete n)),
      Common (A.follow T.realize) X ↔ Zigzag A (X.follow T.components) := by
  have a := (dual T).2
  have b := T.inverses.2
  refine ⟨(criterion _ _).mp (.rev b),?_,?_,?_⟩
  · exact fun A B => (Tamsamani.detects_zigzag a A B).trans (criterion _ _)
  · exact fun X Y => (criterion X Y).symm.trans (Tamsamani.detects_zigzag b X Y)
  intro A X
  rw [← criterion]
  exact ⟨fun h => .join (a.pre A) (h.post T.components),
    fun h => .join (h.post T.realize) (.rev (b.pre X))⟩

theorem proposition_15_1 (n : ℕ) (A B : RelFun I (stages n).relative) :
    Zigzag A B ↔ Common (A.follow (stages n).realize) (B.follow (stages n).realize) :=
  (relative_diagrams (I := I) (stages n)).2.1 A B

end
end WeakUnits.Geometry.Multi.Resolution
