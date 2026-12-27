module
public import WeakUnits.StrictRaisedWords

@[expose] public section

/-! # From the two faces at generators to both natural labels -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison

open AtThree (truncate)
open Native.String (bead point)
open Thicken (front raise)
variable {R : Pre (siteCat 4)} {G : U.Ends → Type}

namespace StrictSide
variable (f : StrictSide U R)

theorem free_ext {C : Type} {T : Signature C d} {F : FaceMap S T} {K : B → Type}
    {L : Layer T} {p q : Step F (free S K) L}
    (e : ∀ a (t : K a), p.val a (includeGen S t) = q.val a (includeGen S t)) : p = q := by
  let r (a) (x : K a) := q.val a (includeGen S x)
  have u := (free_extension (F.pull L) r).2.2
  have eq := (u p.val p.mult e).trans (u q.val q.mult (fun _ _ => rfl)).symm
  exact Step.ext (fun a x => congrFun (congrFun eq a) x)

variable (i : Bool) (s : Subst f.changes f.letters)

theorem square (e : f.restrict i = f.readSubst s) :
    Moving.Square (front i 0) s.baseMap f.baseMap f.raisedBase := by
  intro x h w t
  cases x
  exact congrArg (fun u => Step.val u w t) e

theorem columns (e : f.restrict i = f.readSubst s) :
    Moving.Square (front i 1) s.bandMap f.rows f.raisedRows :=
  (f.square i s e).step (p := f.wire) (by decide)

theorem diagrams (e : f.restrict i = f.readSubst s) :
    Moving.Square (front i 2) s.system f.words f.raisedWords :=
  (f.columns i s e).step (p := onObjects f.obj) (by decide)

/-- All changes in the strict target, before the equivalence test. -/
def replacements : Replacements f.types f.images where
  lab := f.ordinary
  left := Moving.onFace f.label₃ f.words f.raisedWords
    (f.diagrams false _ (free_ext f.first))
  right := Moving.onFace f.label₃ f.words f.raisedWords
    (f.diagrams true _ (free_ext f.last))

end StrictSide

end Comparison

end
end WeakUnits.Cells.Plane
