module
public import WeakUnits.ColumnMoves

@[expose] public section

/-! # The last multiplication as a property of the two input cells -/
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

/-- Omitting the output boundary lets us compare roots without transporting
    across associativity or interchange of the two outside faces. -/
inductive Flag : Fin 4 → ∀ {a b}, (headLayer N).X a → (headLayer N).X b → Prop
  | below {i : Fin 4} {a b c : B} (p : S.P i a b c) {u v : A.X a} {u' v' : A.X b}
      (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) u' v') :
      M.root.test p (bead (N := N) x) (bead (N := N) y) → Flag i x y
  | across {a : B} {u v w : A.X a}
      (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) v w) :
      M.pairTest x y → Flag ⟨d,h⟩ x y

theorem flag_low (p : S.P i a b c) {u' v' : A.X b}
    (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) u' v') :
    M.Flag i x y ↔ M.root.test p (bead (N := N) x) (bead (N := N) y) := by
  refine ⟨?_,.below p x y⟩
  intro f
  cases f with
  | below q _ _ e => cases S.unique p q; exact e
  | across => exact (Nat.lt_irrefl _ (S.below p)).elim

theorem flag_high (x : Cells.Hom (headLayer N) u v) (y : Cells.Hom (headLayer N) v w) :
    M.Flag ⟨d,h⟩ x y ↔ M.pairTest x y := by
  refine ⟨?_,.across x y⟩
  intro f
  cases f with
  | below p => exact (Nat.lt_irrefl _ (S.below p)).elim
  | across _ _ e => exact e

end Marked

end Native
end
end WeakUnits.Cells
