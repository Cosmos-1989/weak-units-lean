module
public import WeakUnits.GroupingMaps

@[expose] public section

/-! # Reading the horizontal product of a row along selected columns -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {u : Nat} (s : Label G Y) (a : l < u) (w : u ≤ Y.outer.len)
    (e : Pick (site 1) Y.outer P.shape l u)

def entryAt (s : Label G Y) (w : u ≤ Y.outer.len)
    (e : Pick (site 1) Y.outer P.shape l u) (j : Nat) (p : l ≤ j) (q : j < u) :
    Strip G P.shape :=
  ⟨_,s.val.entry ⟨j,Nat.lt_of_lt_of_le q w⟩ (e _ p q)⟩

def prefixAt (s : Label G Y) (w : u ≤ Y.outer.len)
    (e : Pick (site 1) Y.outer P.shape l u) (p : l < m) (q : m ≤ u) :
    Strip G P.shape :=
  ⟨_,s.val.read (by decide) l m p (Nat.le_trans q w) (e.clip (Nat.le_refl _) q)⟩

theorem prefix_step (p : l < m) (q : m+1 ≤ u) :
    H (prefixAt s w e p (by omega)) (entryAt s w e m (Nat.le_of_lt p) q)
      (prefixAt s w e (Nat.lt_succ_of_lt p) q) := by
  unfold prefixAt entryAt
  erw [s.val.snoc (by decide) p (Nat.le_trans q w) (e.clip (Nat.le_refl _) q)]
  exact .join (high (by decide) _ _ _) _ _

theorem sum_entries (i : Fin P.outer.len) (f : ∀ j, l ≤ j → j < u → Tile G)
    (h : ∀ j b c, boxes (entryAt s w e j b c) i = f j b c) (p : l < m) (q : m ≤ u) :
    SumTo l u f m (boxes (prefixAt s w e p q) i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|v
    · have t : prefixAt s w e p q = entryAt s w e l (Nat.le_refl _) q :=
        congrArg (Piece.mk _ (A := (vertical G).atShape P.shape))
          (s.val.singleton (by decide) (Nat.le_trans q w) (e.clip (Nat.le_refl _) q))
      rw [t,h]
      exact .first q
    have j : H (boxes (prefixAt s w e v (by omega)) i)
        (boxes (entryAt s w e m (Nat.le_of_lt v) q) i) (boxes (prefixAt s w e p q) i) :=
      Band.multiply (prefix_step s w e v q) i
    erw [h] at j
    exact .extend v q (ih v (by omega)) j

end
end WeakUnits.Cells.Plane.Tiling
