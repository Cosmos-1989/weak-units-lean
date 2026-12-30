module
public import WeakUnits.LiftedRootStrings

@[expose] public section

/-! # Matching rectangles and products on a suspended shape -/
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

theorem rectangle (p : S.P i a b c) {u' v' w' : A.X b}
    (s : Cells.Hom (headLayer N) u v) (t : Cells.Hom (headLayer N) v w)
    (s' : Cells.Hom (headLayer N) u' v') (t' : Cells.Hom (headLayer N) v' w') :
    Common E (F.point (root p (bead (N := N) ((headLayer N).op (high h _ _ _) s t))
      (bead (N := N) ((headLayer N).op (high h _ _ _) s' t'))))
      (F.pair ((headLayer N).op (low p _ _ _ _) s s') ((headLayer N).op (low p _ _ _ _) t t')) := by
  have r := F.lower (Profile.disk n).pair p (bin (N := N) s t) (bin (N := N) s' t')
  erw [total_bin, total_bin] at r
  unfold pair
  erw [← bin_mul (N := N) p s t s' t']
  exact r.symm

theorem lower_inside (k : P.large) {e f g : A.Ends}
    (p : A.next.P i e f g) (x : (N.atShape P.shape).X e) (y : (N.atShape P.shape).X f) :
    Common E (F.draw P.one (Profile.single k) (bead (N := N) ((N.atShape P.shape).op p x y)))
      (F.place (root p (total N P x) (total N P y))) := by
  cases p with
  | top t =>
    obtain rfl : i = ⟨d,h⟩ := Fin.ext t
    erw [F.placed_high]
    exact F.split_column k x y
  | low p =>
    have r := F.lower (Profile.single k) p (bead (N := N) x) (bead (N := N) y)
    erw [total_bead,total_bead] at r
    erw [F.placed_low p,← bead_mul (N := N) p x y]
    exact r

end Frame
end
end WeakUnits.Cells.Native.RootGraph
