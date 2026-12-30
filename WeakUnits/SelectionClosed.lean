module
public import WeakUnits.SelectionReading

@[expose] public section

/-! # Reflection of matching of individual cells across all fibres -/
namespace WeakUnits.StrictTower.Globes.Selection
open Theta Theta.Site Theta.Strings Theta.Collapse Theta.Collapse.Wreath
open Cells
noncomputable section
variable {B : Type} {n : Nat} {S : Signature B n} {K : SetPre (theta 4)}
    {L : Layer S} {M : Layer L.next}

variable {u : Reading K L} {v : Reading K M} {X : Boundary.Realized K}

theorem Embeds.step (E : Embeds u X) (h : Adjacent u v) : Embeds v X where
  separate := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ x y w
    have t (e : Bool) := congrArg (side 4 n e X.obj) w
    have l := t false
    have r := t true
    rw [boundary u v X h,boundary u v X h] at l r
    change value u X a b = value u X a' b' at l
    change value u X a c = value u X a' c' at r
    cases E.separate _ _ l
    cases value_inj u X _ l
    cases value_inj u X _ r
    rfl
  full := by
    rintro i k ⟨a,b,c⟩ ⟨a',b',c'⟩ x y w
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k) with j|j
    · rw [← end_side j true false,← end_side j false false,
        boundary u v X h,boundary u v X h] at w
      obtain ⟨d,p⟩ := E.full (i := i) j b b' w
      exact ⟨_,.low p b c b' c'⟩
    have t : side 4 n true X.obj (value v X ⟨a,b,c⟩ x) =
        side 4 n false X.obj (value v X ⟨a',b',c'⟩ y) := by
      rw [← top_end,← top_end]
      generalize i.val = l at k j w
      subst l
      exact w
    rw [boundary u v X h,boundary u v X h] at t
    change value u X a c = value u X a' b' at t
    cases E.separate _ _ t
    cases value_inj u X _ t
    exact ⟨_,.top j b c c'⟩

/-- Injectivity even when the prescribed walls are allowed to vary. -/
theorem Embeds.injective (E : Embeds u X) :
    Function.Injective (fun x : Sigma L.X => value u X x.1 x.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change value u X a x = value u X b y at h
  cases E.separate _ _ h
  cases value_inj u X a h
  rfl

theorem Embeds.matching (E : Embeds u X) (k : n ≤ 4) {i : Fin 4} (j : i.val < n)
    {a b} (x : L.X a) (y : L.X b) :
    (∃ c, S.P i a b c) ↔
      ∃ z, productAt 4 n i.val X.obj (value u X a x) (value u X b y) z := by
  constructor
  · rintro ⟨c,p⟩
    exact ⟨_,mul u X k p x y⟩
  exact fun h => E.full j x y ((fits k j).mp h)

theorem Embeds.closed (E : Embeds u X) (k : n ≤ 4) {i : Fin 4} (j : i.val < n)
    {a b} (x : L.X a) (y : L.X b) (z : (cells 4 n).obj X.obj) :
    productAt 4 n i.val X.obj (value u X a x) (value u X b y) z ↔
      ∃ c, ∃ p : S.P i a b c, value u X c (L.op p x y) = z := by
  constructor
  · intro t
    obtain ⟨c,p⟩ := (E.matching k j x y).mpr ⟨_,t⟩
    exact ⟨c,p,(coherent k j).unique (mul u X k p x y) t⟩
  rintro ⟨c,p,rfl⟩
  exact mul u X k p x y

end
end WeakUnits.StrictTower.Globes.Selection
