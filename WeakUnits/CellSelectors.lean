module
public import WeakUnits.CellSelectorTest

@[expose] public section

/-! # Selectors and the intrinsic criterion entirely on cells -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d} {T : Signature C d}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {R : Tower 4 S n} {δ : d+n ≤ 4} {p : R.layer.X a}

/-- The tests in this structure mention only the tower and its strict operations. -/
structure Choice (e : d+n ≤ 4) (R : Tower 4 S n) {a : B} (p : R.layer.X a) where
  map : Strict (Slice.atWall S a) (point d n e) R
  preserves : map.preservesCells
  picks : ∀ b : (point d n e).layer.X (), (head map).val () b = p

def Selector.cells (r : R.Recursive) (t : Selector δ R p) : Choice δ R p :=
  ⟨t.map,(Strict.marked_cells (resolution _ _ δ).recursive r _).mp t.marked,t.picks⟩

def Choice.selector (r : R.Recursive) (t : Choice δ R p) : Selector δ R p :=
  ⟨t.map,(Strict.marked_cells (resolution _ _ δ).recursive r _).mpr t.preserves,t.picks⟩

theorem lemma_14_1_cells (δ : d+n ≤ 4) (b : n ≤ 3) (r : R.Recursive) (p : R.layer.X a) :
    Nonempty (Choice δ R p) := ⟨(choose δ b r p).cells r⟩

variable {U : Tower 4 A.next n} {h : d < 4} {x : A.X a} {e : d+1+n ≤ 4}
    {q : U.layer.X (bd x x)}

def passes (h : d < 4) (t : Choice e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
    (∀ y : A.X a, leftDK t.map (b := ()) (high h x x y)) ∧
    ∀ y : A.X a, rightDK t.map (b := ()) (high h y x x)

def intrinsicUnit (h : d < 4) (e : d+1+n ≤ 4) (q : U.layer.X (bd x x)) : Prop :=
  ∃ t : Choice e U q, passes h t

theorem test_choice (w : Closed h U.marks a) (r : U.Recursive) (t : Choice e U q) :
    isUnit w q ↔ passes h t :=
  (criterion w r (t.selector r)).trans (tests_cells w r _)

/-- Neither the strict selectors nor the recursive DK tests use a realization. -/
theorem proposition_14_2_cells (w : Closed h U.marks a) (r : U.Recursive)
    (q : U.layer.X (bd x x)) (e : d+1+n ≤ 4) :
    (isUnit w q ↔ intrinsicUnit h e q) ∧
    (isUnit w q ↔ ∀ t : Choice e U q, passes h t) := by
  obtain ⟨t⟩ := lemma_14_1_cells e (by omega) r q
  exact ⟨⟨fun v => ⟨t,(test_choice w r t).mp v⟩,fun ⟨u,p⟩ => (test_choice w r u).mpr p⟩,
    ⟨fun v u => (test_choice w r u).mp v,fun b => (test_choice w r t).mpr (b t)⟩⟩

theorem action_criterion (r : (Tower.step h A U).Recursive) (q : U.layer.X (bd x x))
    (e : d+1+n ≤ 4) :
    UnitCell h U q ↔ intrinsicUnit h e q :=
  (unit_iff r q).symm.trans (proposition_14_2_cells (r.admits.closed a) r.tail q e).1

end
end WeakUnits.Cells.Native.J
