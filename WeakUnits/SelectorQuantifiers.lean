module
public import WeakUnits.PointSelectionOnNerves

@[expose] public section

variable {width : Nat}

/-! # Weak units tested by one or every strict marked point selector -/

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

abbrev marks (h : d < width) (U : Tower width A.next n) := (Tower.step h A U).marks


/-- The proof of existence of a selector uses at most three inner
dimensions. The ambient signature may use any width up to four. -/
class UpToFour (width : Nat) : Prop where
  le : width ≤ 4

instance : UpToFour 0 := ⟨by decide⟩
instance : UpToFour 1 := ⟨by decide⟩
instance : UpToFour 2 := ⟨by decide⟩
instance : UpToFour 3 := ⟨by decide⟩
instance : UpToFour 4 := ⟨Nat.le_refl 4⟩

theorem inner_bound [UpToFour width] (e : d+1+n ≤ width) : n ≤ 3 := by
  have := UpToFour.le (width := width)
  omega

variable (w : Closed h U.marks a)

def isUnit (q : U.layer.X (bd x x)) : Prop :=
  WeakAt (N := U.system) (h := h) (U := marks h U) w (name U q)

def tests (t : Selector e U q) : Prop :=
  StrictTest (N := U.system) (h := h) (U := marks h U) w (name U q) t.markedMap

theorem criterion (r : U.Recursive) (t : Selector e U q) : isUnit w q ↔ tests w t :=
  intrinsic (U := marks h U) w r.products (good (h := h) (x := x) r e) (picks (h := h) t)

/-- No weak unit at the outer layer is assumed. Only the recursive
inner category and closure of the inner markings enter this test. -/
theorem proposition_14_2 [UpToFour width] (r : U.Recursive) (q : U.layer.X (bd x x)) (e : d+1+n ≤ width) :
    (isUnit w q ↔ ∃ t : Selector e U q, tests w t) ∧
    (isUnit w q ↔ ∀ t : Selector e U q, tests w t) := by
  let t := choose e (inner_bound e) r q
  exact ⟨⟨fun v => ⟨t,(criterion w r t).mp v⟩,fun ⟨u,p⟩ => (criterion w r u).mpr p⟩,
    ⟨fun v u => (criterion w r u).mp v,fun b => (criterion w r t).mpr (b t)⟩⟩

theorem independent (r : U.Recursive) (s t : Selector e U q) : tests w s ↔ tests w t :=
  (criterion w r s).symm.trans (criterion w r t)

end
end WeakUnits.Cells.Native.J
