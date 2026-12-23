module
public import WeakUnits.TamsamaniLifting
public import WeakUnits.FoldedTruncation

@[expose] public section

/-! # All simplex operators in the two coordinate conventions -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

def ordinal (d : Delta m k) : Arrow m k where
  atV i h := (d.app ⟨i,Nat.lt_succ_of_le h⟩).val
  bound i h := Nat.le_of_lt_succ (d.app ⟨i,Nat.lt_succ_of_le h⟩).isLt
  mono i j hi hj e := d.mono ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ e

def simplex (d : Arrow m k) : Delta m k where
  app i := ⟨d.atV i.val (Nat.le_of_lt_succ i.isLt),Nat.lt_succ_of_le (d.bound i.val (Nat.le_of_lt_succ i.isLt))⟩
  mono i j e := d.mono i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e

def idx : {n : Nat} → Shape n → (grid n).Obj
  | 0, _ => ()
  | n+1, p => (p.1,idx (n := n) p.2)

def op : {n : Nat} → {p q : Shape n} → Op p q → (grid n).hom (idx p) (idx q)
  | 0, _, _, _ => ()
  | n+1, _, _, a => (ordinal a.1,op (n := n) a.2)

theorem op_ident (p : Shape n) : op (Op.ident p) = (grid n).unit (idx p) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih p.2)

theorem op_comp (a : Op p q) (b : Op q s) :
    op (Op.comp a b) = (grid n).mul (op a) (op b) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih a.2 b.2)

theorem idx_surj (x : (grid n).Obj) : ∃ p, idx p = x := by
  induction n with
  | zero => exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨p,e⟩ := ih x.2
    exact ⟨(x.1,p),Prod.ext rfl e⟩

theorem terminal (f g : (grid n).hom (idx p) (idx (zero n))) : f = g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (Arrow.ext fun i h =>
      (Nat.eq_zero_of_le_zero (f.1.bound i h)).trans
        (Nat.eq_zero_of_le_zero (g.1.bound i h)).symm) (ih f.2 g.2)

theorem origin (n : Nat) : idx (zero n) = (grid n).pt := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl ih

end
end WeakUnits.Tamsamani.Coordinates
