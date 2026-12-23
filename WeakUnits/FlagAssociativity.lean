module
public import WeakUnits.JoinedFlags

@[expose] public section

/-! # Root associativity for an additional direction -/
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

theorem flag_assoc {a b c e g : A.Ends} (p : A.next.P i a b e) (q : A.next.P i b c g)
    (x : (headLayer N).X a) (y : (headLayer N).X b) (z : (headLayer N).X c) :
    M.Flag i ((headLayer N).op p x y) z ↔ M.Flag i x ((headLayer N).op q y z) := by
  cases p with
  | low p =>
    cases q with
    | top t => exact (Nat.ne_of_lt (S.below p) t).elim
    | low q =>
      obtain ⟨_,r,s⟩ := S.triple p q
      refine (M.flag_low r _ _).trans (Iff.trans ?_ (M.flag_low s _ _).symm)
      exact (iff_of_eq (congrArg (fun l => M.root.test r l (bead (N := N) z))
        (bead_mul (N := N) p x y).symm)).trans
        ((M.root.assoc p r q s (bead (N := N) x) (bead (N := N) y) (bead (N := N) z)).trans
          (iff_of_eq (congrArg (M.root.test s (bead (N := N) x)) (bead_mul (N := N) q y z))))
  | top t =>
    cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) t).elim
    | top =>
      obtain rfl : i = ⟨d,h⟩ := Fin.ext t
      exact (M.flag_high _ _).trans ((M.regroup x y z).trans (M.flag_high _ _).symm)

end Marked

end Native
end
end WeakUnits.Cells
