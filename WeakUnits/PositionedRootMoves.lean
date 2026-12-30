module
public import WeakUnits.PositionedRootSquares

@[expose] public section

/-! # Realizing all elementary moves by common refinements -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

namespace Frame
variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}
    {u v w z : A.X a} {e : A.Ends} (F : Frame (grow h N) E)

theorem place_assoc {a b c e f g : A.Ends}
    (p : A.next.P i a b e) (q : A.next.P i e c g)
    (r : A.next.P i b c f) (s : A.next.P i a f g)
    (x : (headLayer N).X a) (y : (headLayer N).X b) (z : (headLayer N).X c) :
    Common E (F.place (root q ((headLayer N).op p x y) z))
      (F.place (root s x ((headLayer N).op r y z))) := by
  cases p with
  | low p =>
    cases r with
    | top t => exact (Nat.ne_of_lt (S.below p) t).elim
    | low r =>
      obtain ⟨_,q',s'⟩ := S.triple p r
      erw [F.placed_low q', F.placed_low s', ← bead_mul (N := N) p x y,
        ← bead_mul (N := N) r y z]
      exact F.joint (.string (A := headLayer (grow h N)) p q' r s' (bead (N := N) x) (bead (N := N) y) (bead (N := N) z))
  | top t =>
    cases r with
    | low r => exact (Nat.ne_of_lt (S.below r) t).elim
    | top =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext t
      erw [F.placed_high,F.placed_high]
      exact F.regroup x y z

theorem place_exchange {a b c e f g k l m : A.Ends} (ij : i < j)
    (p : A.next.P j a b e) (q : A.next.P j c f g) (r : A.next.P i e g k)
    (s : A.next.P i a c l) (t : A.next.P i b f m) (o : A.next.P j l m k)
    (x : (headLayer N).X a) (y : (headLayer N).X b)
    (z : (headLayer N).X c) (w : (headLayer N).X f) :
    Common E (F.place (root r ((headLayer N).op p x y) ((headLayer N).op q z w)))
      (F.place (root o ((headLayer N).op s x z) ((headLayer N).op t y w))) := by
  have lt : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (A.bound p))
  cases p with
  | low p =>
    cases q with
    | top e => exact (Nat.ne_of_lt (S.below p) e).elim
    | low q =>
      cases s with
      | top e => exact (Nat.ne_of_lt lt e).elim
      | low s =>
        cases t with
        | top e => exact (Nat.ne_of_lt lt e).elim
        | low t =>
          obtain ⟨_,r',o'⟩ := S.rect ij p q s t
          erw [F.placed_low r',F.placed_low o',← bead_mul (N := N) p x y,
            ← bead_mul (N := N) q z w,← bead_mul (N := N) s x z,← bead_mul (N := N) t y w]
          exact F.joint (.grid (A := headLayer (grow h N)) ij p q r' s t o' (bead (N := N) x) (bead (N := N) y)
            (bead (N := N) z) (bead (N := N) w))
  | top v =>
    cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) v).elim
    | top =>
      cases s with
      | top e => exact (Nat.ne_of_lt lt e).elim
      | low s =>
        cases t with
        | top e => exact (Nat.ne_of_lt lt e).elim
        | low t =>
          cases S.unique s t
          obtain rfl : j = ⟨d,h⟩ := Fin.ext v
          erw [F.placed_low s,F.placed_high]
          exact F.rectangle s x y z w

theorem inner_joint {v w : Cut (headLayer N)} (m : Move v w) :
    Common E (F.place v) (F.place w) := by
  cases m with
  | string p q r s x y z => exact F.place_assoc p q r s x y z
  | grid k p q r s t u x y z w => exact F.place_exchange k p q r s t u x y z w

end Frame
end
end WeakUnits.Cells.Native.RootGraph
