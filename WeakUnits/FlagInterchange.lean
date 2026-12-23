module
public import WeakUnits.FlagAssociativity

@[expose] public section

/-! # Root interchange for an additional direction -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}

open Family.Mark
open Native.String
variable {u v w z : A.X a} {e : A.Ends}

namespace Marked
variable (M : Marked (grow h N))

theorem flag_interchange {a b c e f g l m : A.Ends} (ij : i < j)
    (p : A.next.P j a b e) (q : A.next.P j c f g)
    (r : A.next.P i a c l) (s : A.next.P i b f m)
    (x : (headLayer N).X a) (y : (headLayer N).X b)
    (z : (headLayer N).X c) (w : (headLayer N).X f) :
    M.Flag i ((headLayer N).op p x y) ((headLayer N).op q z w) ↔
      M.Flag j ((headLayer N).op r x z) ((headLayer N).op s y w) := by
  have lt : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (A.bound p))
  cases p with
  | low p =>
    cases q with
    | top t => exact (Nat.ne_of_lt (S.below p) t).elim
    | low q =>
      cases r with
      | top t => exact (Nat.ne_of_lt lt t).elim
      | low r =>
        cases s with
        | top t => exact (Nat.ne_of_lt lt t).elim
        | low s =>
          obtain ⟨_,v,u⟩ := S.rect ij p q r s
          refine (M.flag_low v _ _).trans (Iff.trans ?_ (M.flag_low u _ _).symm)
          exact (iff_of_eq (pairEq (M.root.test v) (bead_mul (N := N) p x y).symm
            (bead_mul (N := N) q z w).symm)).trans
            ((M.root.exchange ij p q v r s u (bead (N := N) x) (bead (N := N) y)
              (bead (N := N) z) (bead (N := N) w)).trans
              (iff_of_eq (pairEq (M.root.test u) (bead_mul (N := N) r x z)
                (bead_mul (N := N) s y w))))
  | top t =>
    cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) t).elim
    | top =>
      cases r with
      | top e => exact (Nat.ne_of_lt lt e).elim
      | low r =>
        cases s with
        | top e => exact (Nat.ne_of_lt lt e).elim
        | low s =>
          cases S.unique r s
          obtain rfl : j = ⟨d,h⟩ := Fin.ext t
          exact (M.flag_low r _ _).trans ((M.rectangle r x y z w).trans (M.flag_high _ _).symm)

def innerRoot : Root (headLayer N) where
  test {i _ _ _} _ x y := M.Flag i x y
  assoc p _ q _ := M.flag_assoc p q
  exchange ij p q _ r s _ := M.flag_interchange ij p q r s

end Marked

end Native
end
end WeakUnits.Cells
