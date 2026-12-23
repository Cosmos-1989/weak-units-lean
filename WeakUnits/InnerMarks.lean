module
public import WeakUnits.FlagInterchange

@[expose] public section

/-! # Restriction of compatible presentation data to one column -/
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

theorem across_multiplication (k : P.large) {e f g : A.Ends}
    (p : A.next.P i e f g) (x : (N.atShape P.shape).X e) (y : (N.atShape P.shape).X f) :
    M.holds P.one (Profile.single k) (bead (N := N) ((N.atShape P.shape).op p x y)) ↔
      M.innerRoot.test p (total N P x) (total N P y) := by
  cases p with
  | top t =>
    obtain rfl : i = ⟨d,h⟩ := Fin.ext t
    exact (M.split_column k x y).trans (M.flag_high _ _).symm
  | low p =>
    have r := M.lower (Profile.single k) p (bead (N := N) x) (bead (N := N) y)
    refine (iff_of_eq (congrArg (M.holds P.one (Profile.single k))
      (bead_mul (N := N) p x y).symm)).trans (r.trans ?_)
    exact (iff_of_eq (pairEq (M.root.test p) (total_bead h P x) (total_bead h P y))).trans
      (M.flag_low p _ _).symm

def inside : Marked N where
  root := M.innerRoot
  holds P k {_} x := M.holds P.one (Profile.single k) (bead (N := N) x)
  refine := fun {_ _} u v f p k {_} x => M.suspended u v f p k x
  lower := fun {_} k {_ _ _ _} p x y => M.across_multiplication k p x y

end Marked

namespace String

def readHead (N : System A.next (site n)) (F : ∀ e, (headLayer N).X e → Prop)
    (a : B) (s : String N a (susp (topGlobe n).obj)) :=
  F _ (readBead N _ s).2

theorem readHead_bead (F : ∀ e, (headLayer N).X e → Prop) (x : (headLayer N).X e) :
    readHead N F _ (bead (N := N) x) ↔ F e x := Iff.rfl

end String

end Native
end
end WeakUnits.Cells
