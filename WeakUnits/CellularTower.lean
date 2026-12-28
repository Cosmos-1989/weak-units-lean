module
public import WeakUnits.CellSelectors
public import WeakUnits.CellCompositions

@[expose] public section

variable {width : Nat}

/-! # An intrinsic definition for towers in up to four directions -/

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

def UnitsAt (h : d < width) (U : Tower width A.next n) (a : B) : Prop :=
  ∀ x : A.X a, ∃ q : Cells.Hom U.layer x x, intrinsicUnit h (boundary (U := U) h) q

/-- A recursive test in sets. No outer unit is required to test the inner operations. -/
def Cellular {B : Type} {d n : Nat} {S : Signature B d width} (X : Tower width S n) : Prop :=
  Tower.rec (motive := fun {_ _} _ _ _ => Prop) (fun _ => True)
    (fun h _ U tail => tail ∧ ∀ a, ClosedAt h U a ∧ UnitsAt h U a) X

variable {h : d < width} {U : Tower width A.next n} {R : Tower width S n}

theorem admits_cells [UpToFour width] (r : U.Recursive) :
    Admits (N := U.system) (h := h) (marks h U) ↔
    ∀ a, ClosedAt h U a ∧ UnitsAt h U a := by
  constructor
  · intro z a
    refine ⟨(closedAt_iff a r).mp (z.closed a),?_⟩
    intro x
    obtain ⟨v,s⟩ := z.units a x
    refine ⟨read U v,(proposition_14_2_cells (z.closed a) r _ _).1.mp ?_⟩
    unfold isUnit
    rw [name_read]
    exact s
  intro z
  let c : ∀ a, Closed h U.marks a := fun a => (closedAt_iff a r).mpr (z a).1
  refine ⟨c,?_⟩
  intro a x
  obtain ⟨q,k⟩ := (z a).2 x
  exact ⟨name U q,(proposition_14_2_cells (c a) r q _).1.mpr k⟩

theorem cellular_iff [UpToFour width] (R : Tower width S n) : Cellular R ↔ R.Recursive := by
  induction R with
  | last => exact Iff.rfl
  | step h A U ih =>
    change (Cellular U ∧ ∀ a, ClosedAt h U a ∧ UnitsAt h U a) ↔ _
    rw [Tower.Recursive,ih]
    exact and_congr_right fun r => (admits_cells r).symm

theorem selector_exists [UpToFour width] (e : d+n ≤ width) (b : n ≤ 3) (r : Cellular R) (p : R.layer.X a) :
    Nonempty (Choice e R p) :=
  lemma_14_1_cells e b ((cellular_iff R).mp r) p

theorem independence [UpToFour width] (r : Cellular U) (g : ClosedAt h U a) {x : A.X a}
    {q : Cells.Hom U.layer x x} {e : d+1+n ≤ width} (s t : Choice e U q) :
    passes h s ↔ passes h t := by
  have v := (cellular_iff U).mp r
  have w := (closedAt_iff a v).mpr g
  exact (test_choice w v s).symm.trans (test_choice w v t)

end
end WeakUnits.Cells.Native.J
