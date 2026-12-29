module
public import WeakUnits.GlobularFamilyLocalization
public import WeakUnits.SplitRepresentables
public import WeakUnits.FrameLifting

@[expose] public section

/-! # Extending constant labels across a representable pushout product -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)

open Entire.Frame (incl side edge joint)
variable (r : C.hom x y) (i : Map K L)

theorem independent (u : Transform ((represented y).tensor L) (constant C S))
    (a : C.hom x y) (t : L.obj n) :
    (u.val x).app (m := n) (a,t) = (u.val y).app (m := n) (C.unit y,t) :=
  (congrArg (fun f => (u.val x).app (m := n) (f,t)) (C.right a).symm).trans
    (u.natural a (C.unit y,t))

def extend (u : Transform (Entire.Frame.object (rep r) i) (constant C S)) :
    Transform ((represented y).tensor L) (constant C S) where
  val _ :=
    { app := fun t => (((side (rep r) i).thenMap u).val x).app (C.unit x,t.2)
      natural := fun a t => (((side (rep r) i).thenMap u).val x).natural a (C.unit x,t.2) }
  natural _ _ := rfl

theorem extend_frame (u : Transform (Entire.Frame.object (rep r) i) (constant C S)) :
    (incl (rep r) i).thenMap (extend r i u) = u := by
  apply joint
  · apply Transform.ext
    rintro b n ⟨a,t⟩
    exact (independent ((side (rep r) i).thenMap u) a t).symm
  apply Transform.ext
  rintro b n ⟨a,t⟩
  exact (independent ((edge (rep r) i).thenMap u) (C.mul (C.unit x) r) t).trans
    (independent ((edge (rep r) i).thenMap u) a t).symm

theorem relative_kan (p : Transform X (constant C S)) (h : Bisimplex.Injective p)
    (d : C.hom y x) (e : C.mul r d = C.unit x) :
    KanFibration ((rep r).into X) := by
  intro Z U V j w
  apply Entire.Frame.lifts (rep r) (Entire.Saturation.mono e) j
  intro u
  obtain ⟨v,l,_⟩ := h (incl (rep r) j.embed) (Entire.Frame.mono _ _)
    (Box.local_right _ _ (j.vertical w)) u (extend r j.embed (u.thenMap p))
    (extend_frame _ _ _).symm
  exact ⟨v,l⟩

theorem action_kan (p : Transform X (constant C S)) (h : Bisimplex.Injective p)
    (d : C.hom y x) (e : C.mul r d = C.unit x) :
    KanFibration (X.act r) := by
  rw [← Entire.Saturation.reduction]
  exact Bar.Diagram.NatMap.kan_seq (Bar.Diagram.NatMap.kan_seq
    (Pasting.TrivialFibration.kan (Entire.yoneda y X).symm.trivial)
    (relative_kan _ p h d e)) (Pasting.TrivialFibration.kan (Entire.yoneda x X).trivial)

end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
