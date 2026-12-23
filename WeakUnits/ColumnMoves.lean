module
public import WeakUnits.TernaryStrings

@[expose] public section

/-! # Associative and rectangular moves with a new outer direction -/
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

abbrev pairTest (s : Cells.Hom (headLayer N) u v) (t : Cells.Hom (headLayer N) v w) :=
  M.holds (Profile.disk n).two (Profile.disk n).pair (bin (N := N) s t)

theorem regroup (s : Cells.Hom (headLayer N) u v) (t : Cells.Hom (headLayer N) v w)
    (r : Cells.Hom (headLayer N) w z) :
    M.pairTest ((headLayer N).op (high h _ _ _) s t) r ↔
      M.pairTest s ((headLayer N).op (high h _ _ _) t r) := by
  let D := Profile.disk n
  let F := M.holds D.two D.pair (a := a)
  have eq (k : Nat) (l : 0 < k) (p : k < 3) :=
    M.refine D.pair D.triple _ (D.merge_pos k l p) (D.merge_active k l p)
      (tri (N := N) (P := D) s t r)
  exact (iff_of_eq (congrArg F (merge_left (N := N) (P := D) s t r h).symm)).trans
    ((eq 2 (by decide) (by decide)).trans
      ((eq 1 (by decide) (by decide)).symm.trans
        (iff_of_eq (congrArg F (merge_right (N := N) (P := D) s t r h)))))

theorem rectangle (p : S.P i a b c) {u' v' w' : A.X b}
    (s : Cells.Hom (headLayer N) u v) (t : Cells.Hom (headLayer N) v w)
    (s' : Cells.Hom (headLayer N) u' v') (t' : Cells.Hom (headLayer N) v' w') :
    M.root.test p (bead (N := N) ((headLayer N).op (high h _ _ _) s t))
      (bead (N := N) ((headLayer N).op (high h _ _ _) s' t')) ↔
    M.pairTest ((headLayer N).op (low p _ _ _ _) s s')
      ((headLayer N).op (low p _ _ _ _) t t') := by
  have r := M.lower (Profile.disk n).pair p (bin (N := N) s t) (bin (N := N) s' t')
  rw [total_bin, total_bin] at r
  exact r.symm.trans (iff_of_eq (congrArg (M.holds (Profile.disk n).two (Profile.disk n).pair)
    (bin_mul (N := N) p s t s' t')))

end Marked

end Native
end
end WeakUnits.Cells
