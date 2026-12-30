module
public import WeakUnits.PuncturedFrameOfTerms

@[expose] public section

/-! # Realizing both sorts of binary cuts one dimension in -/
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

abbrev pair (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) v w) :=
  F.draw (Profile.disk n).two (Profile.disk n).pair (bin (N := N) x y)

inductive Position : Fin 4 → ∀ {a b}, (headLayer N).X a → (headLayer N).X b → T → Prop
  | below {i : Fin 4} {a b c : B} (p : S.P i a b c) {u v : A.X a} {u' v' : A.X b}
      (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) u' v') :
    Position i x y (F.point (root p (bead (N := N) x) (bead (N := N) y)))
  | across {a : B} {u v w : A.X a}
      (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) v w) :
    Position ⟨d,h⟩ x y (F.pair x y)

theorem position (t : Cut (headLayer N)) : ∃ s, F.Position t.axis t.left t.right s := by
  rcases t with ⟨i,a,b,c,p,x,y⟩
  cases p with
  | low p => exact ⟨_,.below p x y⟩
  | top k =>
    obtain rfl : i = ⟨d,h⟩ := Fin.ext k
    exact ⟨_,.across x y⟩

def place (t : Cut (headLayer N)) := Classical.choose (F.position t)

theorem placed_low (p : S.P i a b c) {u' v' : A.X b}
    {q : A.next.P i (bd u v) (bd u' v') e}
    (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) u' v') :
    F.place (root q x y) = F.point (root p (bead (N := N) x) (bead (N := N) y)) := by
  have k : F.Position i x y (F.place (root q x y)) :=
    Classical.choose_spec (F.position (root q x y))
  generalize F.place (root q x y) = t at k ⊢
  cases k with
  | below r => cases S.unique p r; rfl
  | across => exact (Nat.lt_irrefl _ (S.below p)).elim

theorem placed_high {q : A.next.P ⟨d,h⟩ (bd u v) (bd v w) e}
    (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) v w) :
    F.place (root q x y) = F.pair x y := by
  have k : F.Position ⟨d,h⟩ x y (F.place (root q x y)) :=
    Classical.choose_spec (F.position (root q x y))
  generalize F.place (root q x y) = t at k ⊢
  cases k with
  | below r => exact (Nat.lt_irrefl _ (S.below r)).elim
  | across => rfl

end Frame
end
end WeakUnits.Cells.Native.RootGraph
