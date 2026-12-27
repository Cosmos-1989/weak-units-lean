module
public import WeakUnits.RealPadding

@[expose] public section

/-! # Evaluation of unary sheets and optional stacks under any renaming -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

variable (f : ∀ w, G w → K w)

def tint (A : Nat → Ink G) (d : Nat) : Ink K := fun j e => f _ (A d j e)

variable {A B : Nat → Ink G} {x y z : Tile G}

theorem Front.rename (h : Front A x m y) :
    Front (tint f A) ((Subst.rename f).act x) m ((Subst.rename f).act y) := by
  cases h with
  | zero => exact .zero
  | add s p => exact .add (s.rename f) ((Subst.rename f).products p)

theorem Back.rename (h : Back A x m y) :
    Back (tint f A) ((Subst.rename f).act x) m ((Subst.rename f).act y) := by
  cases h with
  | zero => exact .zero
  | add s p => exact .add (s.rename f) ((Subst.rename f).products p)

theorem Wrap.rename (h : Wrap A B m n x z) :
    Wrap (tint f A) (tint f B) m n ((Subst.rename f).act x) ((Subst.rename f).act z) := by
  obtain ⟨y,a,b⟩ := h
  exact ⟨_,a.rename f,b.rename f⟩

end Ribbon

end
end WeakUnits.Cells.Plane
