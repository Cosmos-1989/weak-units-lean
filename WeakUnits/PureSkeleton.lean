module
public import WeakUnits.PureBinary

@[expose] public section

/-! # On the pure positive site the lower skeleton is read on the source -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


def low (n : Nat) : (siteCat n).Obj → Prop
  | none => True
  | some x => (height n).low x.val

def bound (n : Nat) : Height (system n) where
  low := low n
  active := by
    intro x y a h k
    cases x <;> cases y
    · trivial
    · cases a
    · trivial
    exact (height n).active h k
  inert := by
    intro x y b h k
    cases x <;> cases y
    · trivial
    · cases b
    · exact False.elim h
    exact (height n).inert h k

theorem reflects_height (n : Nat) {x y : (theta n).Obj} (f : (theta n).hom x y)
    (u : (site n).has f) (k : (height n).low y) : (height n).low x := by
  induction n with
  | zero => exact k
  | succ n ih =>
    intro i
    obtain ⟨j,p⟩ := Increasing.hits u.1 i
    exact ih (Hom.inner f i j p) (u.2 i j p) (k j)

theorem low_pre {x y : (siteCat n).Obj} (f : (siteCat n).hom x y) (k : low n y)
    (real : y ≠ (siteCat n).pt) : low n x := by
  cases y with
  | none => exact (real rfl).elim
  | some y =>
    cases x with
    | none => cases f
    | some x => exact reflects_height n f.val f.property k

theorem skeleton {x y : (siteCat n).Obj} (f : (siteCat n).hom x y) (real : y ≠ (siteCat n).pt) :
    ((bound n).sk y).has f ↔ low n x := by
  refine ⟨fun h => low_pre ((system n).principal f) h ?_,(bound n).source f⟩
  intro e
  have u := (system n).embed f
  rw [e] at u
  cases y with
  | none => exact real rfl
  | some y => cases u

abbrev union (y : (siteCat n).Obj) : Part (yo (C := siteCat n) y) :=
  ((system n).core y).union ((bound n).sk y)

theorem membership {x y : (siteCat n).Obj} (f : (siteCat n).hom x y) (real : y ≠ (siteCat n).pt) :
    (union y).has f ↔ ((system n).core y).has f ∨ low n x :=
  or_congr Iff.rfl (skeleton f real)

theorem enlarged {Y : Pre (siteCat n)} (h : SegalFibrant (system n) Y) (x : (siteCat n).Obj) :
    TrivialFibration (restrictMap Y (top (union x))) :=
  (exact_mapping _).mp ((bound n).enlarged_exact (cylinders_of_retracts
    (Moving.of_injective h.injective)) h.locality x)

end
end WeakUnits.Theta.Positive.PureSite
