module
public import WeakUnits.JointMotion
public import WeakUnits.SimultaneousPaths

@[expose] public section

/-! # Contraction to a single label for each vertex, relative to constant labels -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

open Bar (nerve)
variable {A} {N : Nat}

abbrev Points (F : Index V W) (S : Shape C) :=
  ∀ i : Fin (S.len+1), Bar.Contracts (AtVertex F (S := S) i)

def stopAt (r : Points F S) : Motions F S :=
  fun i => Bar.induced (Bar.fix _ (r i).point)

theorem deform (A : Boundary P Z) (r : Points F S) :
    Over.Rel (constantJoints A F S).map.range (Over.ident _) (moveValues A (stopAt r)) := by
  refine (Over.Rel.of_eq (no_motion A F S).symm).trans ?_
  exact Over.Rel.simultaneous (E := VertexNerve F S) (f := fun _ => Pasting.identity _)
    (g := stopAt r) (moveValues A)
    (fun d => .step (motionPath A d) (motion_still A d)) (fun i => (r i).eq)

def evalJoints (s : (jointBase A F S).Section n) (r : Points F S) :
    (A.key S.len).space.obj n :=
  ⟨s.value,fun i => valueAt s (Bar.String.const (r i).point n) (Arrow.ident n),
    fun i => (value_over s (Bar.String.const (r i).point n) _).trans (Z.ident _)⟩

theorem lands (A : Boundary P Z) (r : Points F S) (s : (jointBase A F S).Section n) :
    (constantJoints A F S).map.range.has ((moveValues A (stopAt r)).map.app s) :=
  ⟨evalJoints s r,Bar.Diagram.Base.Section.ext rfl
    (Bar.Cone.ext fun _ u => Record.ext rfl fun i =>
      value_move s (Bar.String.const (r i.val).point n) (Arrow.ident n) u)⟩

theorem constant_mono (A : Boundary P Z) (r : Points F S) :
    Function.Injective ((constantJoints A F S).map.app (m := n)) := by
  have back (x : (A.key S.len).space.obj n) :
      evalJoints ((constantJoints A F S).map.app x) r = x :=
    Record.ext rfl fun i => (tip P).ident (x.item i)
  exact fun {a b} e => (back a).symm.trans ((congrArg (fun z => evalJoints z r) e).trans (back b))

end
end Rect
end Positive
end WeakUnits.Theta
