module
public import WeakUnits.BinaryCore

@[expose] public section

/-! # The pure positive site and binary terms specified by their trees -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
noncomputable section
variable {n : Nat}

theorem point_pure (n : Nat) : Pure n (theta n).pt := by
  cases n with
  | zero => exact ⟨0,fun _ e => e⟩
  | succ n =>
    refine ⟨0,?_⟩
    rintro e (⟨_,h⟩|⟨i,_⟩)
    · exact h
    exact Fin.elim0 i

def positive (n : Nat) : Wide (theta n) :=
  Nat.rec (motive := fun k => Wide (theta k)) (Wide.all _) (fun _ w => w.step) n

def trees (n : Nat) (w : Wide (theta n)) : Subsite w := ⟨Pure n,point_pure n⟩

abbrev restricted (n : Nat) (w : Wide (theta n)) := Augmented.cat (trees n w).arrows

def disk (n : Nat) : (theta n).Obj :=
  Nat.rec (motive := fun k => (theta k).Obj) () (fun _ x => block 1 x) n

def pair : (n : Nat) → Fin n → (theta n).Obj
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (block 2 (disk n)) (fun j => block 1 (pair n j)) i

def globe : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => Shape.len x ≤ 1 ∧ ∀ i, globe n (Shape.slot x i)

def lower : (n : Nat) → (theta n).Obj → Prop
  | 0, _ => False
  | n+1, x => ∀ i, lower n (Shape.slot x i)

def inert : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Inert (Hom.outer f) ∧
      ∀ i j p, inert n (Hom.inner f i j p)

def active : (n : Nat) → ∀ {x y}, (theta n).hom x y → Prop
  | 0, _, _, _ => True
  | n+1, _, _, f => Support.Ordinal.Active (Hom.outer f) ∧
      ∀ i j p, active n (Hom.inner f i j p)

abbrev shapes (n : Nat) := restricted n (site n)

theorem positive_eq (n : Nat) : positive n = site n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Wide.step h

theorem disk_eq (n : Nat) : disk n = (Collapse.topGlobe n).obj := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg (block 1) h

theorem pair_eq (n : Nat) (i : Fin n) : pair n i = Binary.shape n i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n h =>
    cases i using Fin.cases with
    | zero => exact congrArg (block 2) (disk_eq n)
    | succ j => exact congrArg (block 1) (h j)

end
end WeakUnits.Theta.Positive.PureSite.Direct
