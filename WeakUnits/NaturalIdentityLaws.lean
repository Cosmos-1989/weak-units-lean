module
public import WeakUnits.GlobalIdempotence

@[expose] public section

/-! # Weak units are precisely the identities up to natural homotopy -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}

open RealizedProduct (Inverse)

theorem cancel_square {C : Cat} {M : Pre C} {f : Transform M M}
    (a : Inverse f) (s : Same (f.thenMap f) f) : Same f (Transform.id _) := by
  have u : Same (a.map.thenMap f) (Transform.id M) := a.right
  exact (u.post f).symm.trans ((s.pre a.map).trans u)

theorem inverse_of_identity {C : Cat} {M : Pre C} {f : Transform M M}
    (u : Same f (Transform.id _)) : Nonempty (Inverse f) :=
  ⟨⟨Transform.id _,u,u⟩⟩

variable (p : U.layer.X (bd x x))
include r

theorem left_identity (e : WeakUnit D p) (y : A.X a) :
    Same (left D p y) (Transform.id _) :=
  cancel_square (Classical.choice (((criterion D p).mpr e).2.1 y)) (left_square D r p e.idem y)

theorem right_identity (e : WeakUnit D p) (y : A.X a) :
    Same (right D p y) (Transform.id _) :=
  cancel_square (Classical.choice (((criterion D p).mpr e).2.2 y)) (right_square D r p e.idem y)

/-- The reverse implication recovers idempotence by evaluation at the
candidate itself. No pre-existing system of units is needed. -/
theorem identity_iff :
    WeakUnit D p ↔ (∀ y, Same (left D p y) (Transform.id _)) ∧
      ∀ y, Same (right D p y) (Transform.id _) := by
  refine ⟨fun e => ⟨left_identity D r p e,right_identity D r p e⟩,?_⟩
  rintro ⟨l,b⟩
  refine (criterion D p).mp ⟨(idempotence_iff D r p).mp ?_,
    fun y => inverse_of_identity (l y),fun y => inverse_of_identity (b y)⟩
  exact (Rect.Direct.component (p := left D p x) (q := Transform.id _) (l x)
    (theta n).pt).vertices (vertex U p)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
