module
public import WeakUnits.RefinementCoordinates

@[expose] public section

/-! # Recovery of each projected column from an active horizontal product -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}
variable {u : Nat} {t : Label G Y} (D : Widths U)
    {e e' : Pick (site 1) Y.outer P.shape l u}

def FullSelection (e : Pick (site 1) Y.outer P.shape l u) :=
  ∀ j a b, (Support.thetaSystem 1).active (e j a b).val

theorem entry_width (t : Label G Y) (w : u ≤ Y.outer.len)
    (h : FullSelection e) (i : Nat) (a : l ≤ i) (b : i < u) :
    Band.width D P.positive (entryAt t w e i a b) =
      D.len (result (Y.slot ⟨i,by omega⟩) (row t ⟨i,by omega⟩)).src := by
  let j : Fin Y.outer.len := ⟨i,by omega⟩
  let r := row t j
  let f : Theta.Hom P.outer (Y.slot j).outer := (e j a b).val
  have p : f.outer.first = 0 := (h _ a b).1.1
  have q (k : Nat) (v : k ≤ (Y.slot j).outer.len) (s : k = 0) :
      D.len (Band.edge r k v) = D.len (Band.edge r 0 (Nat.zero_le _)) := by subst k; rfl
  exact q _ (f.outer.bound 0 (Nat.zero_le _)) p

include D in
theorem rigid_prefix (w : u ≤ Y.outer.len) (h : FullSelection e) (g : FullSelection e')
    (p : l < m) (q : m ≤ u) (k : prefixAt t w e p q = prefixAt t w e' p q) :
    ∀ j a (b : j < m), entryAt t w e j a (by omega) = entryAt t w e' j a (by omega) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|v
    · have first (e : Pick (site 1) Y.outer P.shape l u) :
          prefixAt t w e p q = entryAt t w e l (Nat.le_refl _) q :=
        congrArg (Piece.mk _ (A := (vertical G).atShape P.shape))
          (t.val.singleton (by decide) (Nat.le_trans q w) (e.clip (Nat.le_refl _) q))
      intro j a b
      obtain rfl : j = l := by omega
      exact (first e).symm.trans (k.trans (first e'))
    have A := prefix_step t w e v q
    have B := prefix_step t w e' v q
    rw [k] at A
    have r := Band.width_add D P.positive A
    have s := Band.width_add D P.positive B
    have c := (entry_width D t w h m (Nat.le_of_lt v) q).trans
      (entry_width D t w g m (Nat.le_of_lt v) q).symm
    have z := Band.rigid D P.positive A B (by rw [c] at r; exact Nat.add_right_cancel (r.symm.trans s))
    intro j a b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|b
    · exact z.2
    exact ih v (by omega) z.1 j a b

end
end WeakUnits.Cells.Plane.Tiling
