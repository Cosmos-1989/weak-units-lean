module
public import WeakUnits.OptimalRoute

@[expose] public section

/-! # A well-founded grade decreasing on every proper subpasting -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

open Band Panel

theorem price_mono (p : Subword x y) (e : number D x = number D y) : price D x ≤ price D y := by
  rcases Nat.eq_zero_or_pos (number D y) with h|h
  · simp only [price,e,h,ite_true,Nat.le_refl]
  obtain ⟨l,k,t,m⟩ := trim p e (best D y).path (height_pos D h)
  have q := price_le D (x := x) (e.symm ▸ h) k (Nat.le_trans (height_le D p) (Nat.le_of_eq t.symm))
  conv => rhs; unfold price; rw [ite_eq_right (Nat.ne_of_gt h)]
  exact Nat.le_trans q m

theorem price_strict (p : Subword x y) (e : number D x = number D y) (h : 0 < number D y)
    (a : Seamless y) (n : x ≠ y) : price D x < price D y := by
  obtain ⟨l,k,t,m⟩ := trim_strict p e (best D y).path (height_pos D h) a n
  have q := price_le D (x := x) (e.symm ▸ h) k (Nat.le_trans (height_le D p) (Nat.le_of_eq t.symm))
  conv => rhs; unfold price; rw [ite_eq_right (Nat.ne_of_gt h)]
  exact Nat.lt_of_le_of_lt q m

abbrev Rank := Nat × Nat × Nat
abbrev order : Rank → Rank → Prop := Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)
theorem founded : WellFounded order := (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

def rank (x : Tile G) : Rank := (number D x,price D x,area x)

theorem rank_strict (p : Subword x y) (h : area x < area y) : order (rank D x) (rank D y) := by
  unfold rank
  rcases Nat.eq_or_lt_of_le (show number D x ≤ number D y from p.nonincrease _) with e|e
  · have a := price_mono D p e
    rw [e]
    apply Prod.Lex.right
    rcases Nat.eq_or_lt_of_le a with v|v
    · rw [v]; exact .right _ h
    exact .left _ _ v
  exact .left _ _ e

open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {p q : Alphabet.Word (two G)}

theorem rank_factor (v : Term.Factor (pureNerve (two G)) q p) :
    order (rank D (readDisk q)) (rank D (readDisk p)) :=
  rank_strict D (Fragment.factor v) (Fragment.less v)

/-- The area of the padded word may grow arbitrarily. Only the first
    two coordinates of the protected word need to be controlled. -/
theorem rank_after {K : U.Ends → Type} (a : Tile K) (v : Term.Factor (pureNerve (two G)) q p)
    (s : Seamless (readDisk p)) (h : 0 < number D (readDisk p))
    (b : number D (readDisk p) = number D a) (c : price D (readDisk p) ≤ price D a) :
    order (rank D (readDisk q)) (rank D a) := by
  have u := Fragment.factor v
  unfold rank
  rcases Nat.eq_or_lt_of_le (u.nonincrease (branches D G)) with e|e
  · have l := price_strict D u e h s (fun k => Nat.ne_of_lt (Fragment.less v) (congrArg area k))
    change number D _ = number D _ at e
    rw [e,b]
    exact .right _ (.left _ _ (Nat.lt_of_lt_of_le l c))
  exact .left _ _ (Nat.lt_of_lt_of_eq e b)

end Paths

end
end WeakUnits.Cells.Plane
