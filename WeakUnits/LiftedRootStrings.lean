module
public import WeakUnits.BinaryPositionTotals

@[expose] public section

/-! # Common refinements by actual strings and pairs of columns -/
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

theorem regroup (s : Cells.Hom (headLayer N) u v) (t : Cells.Hom (headLayer N) v w)
    (r : Cells.Hom (headLayer N) w z) :
    Common E (F.pair ((headLayer N).op (high h _ _ _) s t) r)
      (F.pair s ((headLayer N).op (high h _ _ _) t r)) := by
  let D := Profile.disk n
  let x := tri (N := N) (P := D) s t r
  refine ⟨F.draw D.three D.triple x,?_,?_⟩
  · unfold pair
    erw [← merge_left (N := N) (P := D) s t r h]
    exact ⟨F.refine D.pair D.triple _ (D.merge_pos 2 (by decide) (by decide))
      (D.merge_active 2 (by decide) (by decide)) x⟩
  · unfold pair
    erw [← merge_right (N := N) (P := D) s t r h]
    exact ⟨F.refine D.pair D.triple _ (D.merge_pos 1 (by decide) (by decide))
      (D.merge_active 1 (by decide) (by decide)) x⟩

theorem split_column (r : P.large) (s : Cells.Hom (N.atShape P.shape) u v)
    (t : Cells.Hom (N.atShape P.shape) v w) :
    Common E (F.draw P.one (Profile.single r)
      (bead (N := N) ((N.atShape P.shape).op (high h _ _ _) s t)))
      (F.pair (total N P s) (total N P t)) := by
  let x := bin (N := N) s t
  refine ⟨F.draw P.two P.pair x,?_,?_⟩
  · erw [← outside (N := N) s t h]
    exact ⟨F.refine (Profile.single r) P.pair _ (positive_leg _ _ .out) (outside_active _) x⟩
  · unfold pair
    erw [← bin_along (N := N) s t h P.arrow P.pos]
    exact ⟨F.refine (Profile.disk n).pair P.pair (expandMap P.arrow 2) (expanded _ P.pos 2)
      ⟨⟨rfl,rfl⟩,fun _ _ _ => P.active⟩ x⟩

end Frame
end
end WeakUnits.Cells.Native.RootGraph
