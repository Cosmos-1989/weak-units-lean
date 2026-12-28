module
public import WeakUnits.SelectorQuantifiers
public import WeakUnits.CellTranslationTest
public import WeakUnits.NativeSelectorProduct

@[expose] public section

variable {width : Nat}

/-! # Idempotence and the two translations for each actual selector -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Labels (ClassOf)
open Labels
open Theta.Positive.Selector
open Realization (Pointwise send)
variable (w : Closed h U.marks a) (r : U.Recursive)

include r in
theorem left_cells (t : Selector e U q) (y : A.X a) :
    Pointwise (send (leftAction (table h w) x y t.markedMap)) ↔
      leftDK t.map (b := ()) (high h x x y) := by
  have g : Binary.Computes (leftAction (table h w) x y t.markedMap)
      (Binary.left (n := n) (b := ()) (high h x x y) t.map.onNerve) :=
    fun i s u => strict_left (t := i) w t.markedMap s u
  exact g.iff.trans (left_iff r (resolution _ _ e).recursive t.map (b := ()) _ ⟨_,g⟩)


include r in
theorem right_cells (t : Selector e U q) (y : A.X a) :
    Pointwise (send (rightAction (table h w) y x t.markedMap)) ↔
      rightDK t.map (b := ()) (high h y x x) := by
  have g : Binary.Computes (rightAction (table h w) y x t.markedMap)
      (Binary.right (n := n) (b := ()) (high h y x x) t.map.onNerve) :=
    fun i u s => strict_right (t := i) w t.markedMap s u
  exact g.iff.trans (right_iff r (resolution _ _ e).recursive t.map (b := ()) _ ⟨_,g⟩)

def cellTests (h : d < width) (t : Selector e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
    (∀ y : A.X a, leftDK t.map (b := ()) (high h x x y)) ∧
    ∀ y : A.X a, rightDK t.map (b := ()) (high h y x x)

include r in
theorem tests_cells (t : Selector e U q) : tests w t ↔ cellTests h t := by
  refine and_congr ?_ (and_congr (forall_congr' (left_cells w r t))
    (forall_congr' (right_cells w r t)))
  change ClassOf U.marks _ ((U.system.atShape (theta n).pt).op
    (high h x x x) (name U q) (name U q)) (name U q) ↔ _
  rw [named_product]
  exact classes r _ _ _

end
end WeakUnits.Cells.Native.J
