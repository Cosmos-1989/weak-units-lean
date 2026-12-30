module
public import WeakUnits.RealizedEssentialSurjectivity

@[expose] public section

/-! # Independence and idempotence of the images of weak units -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open RealizedProduct (Same)
open Pasting.Translation (on_equal on_equal')
variable (r : (step h A U).Recursive) {i j k l : A.X a}

namespace Classes
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked)
    (s : (step h A' V).Recursive) (E : Binary h V (f.map a))

variable (x : A.X a)

include s in
theorem push_idempotent :
    product E (action e (identity D r x)) (action e (identity D r x)) =
      action e (identity D r x) := by
  rw [← action_product D r s E e,left]

theorem push_test (u : U.layer.X (bd x x)) (v : WeakUnit D u) :
    action e (identity D r x) = identity E s (F.val a x) ↔ WeakUnit E (image p u) := by
  rw [← (identity_iff D r u).mpr v,action_arrow]
  exact identity_iff E s _

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
