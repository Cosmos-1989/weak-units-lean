module
public import WeakUnits.CechContraction
public import WeakUnits.CechAnchors

@[expose] public section

/-! # The diagonal of the Čech diagram contracts over a vertex-surjective Kan cover -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting.Transport (Anchors)
variable {q}

def lift (b : Anchors q) (S : Shape C) :
    Map (X.obj S) ((cech q).diagonal.obj S) where
  app x := ⟨x,fun i j => b.choose ((atV X S j).app x) i,fun i j => b.over ((atV X S j).app x) i⟩
  natural u t := Labels.ext rfl fun i j =>
    (congrArg (fun z => b.choose z i) ((atV X S j).natural u t)).trans (b.stable u _ i).symm

def blendTime (b : Anchors q) (S : Shape C) (x : ((cech q).diagonal.obj S).obj n)
    (t : Arrow n 1) : ((cech q).diagonal.obj S).obj n where
  val := x.val
  tag i j := if t.atV i.val (Nat.le_of_lt_succ i.isLt) = 0 then
      ((lift b S).app x.val).tag i j else x.tag i j
  atTag i j := by
    split
    · exact b.over _ _
    exact x.atTag i j

def motion (b : Anchors q) (S : Shape C) :
    Homotopy (((projection q).val S).thenMap (lift b S))
      (Pasting.identity ((cech q).diagonal.obj S)) where
  run := blendTime b S
  natural := by
    intro m n u x t
    refine Labels.ext rfl ?_
    intro i j
    let d := Ordinal.atVertex u i
    change (if t.atV d.val _ = 0 then _ else _) =
      V.act u (if t.atV d.val _ = 0 then _ else _)
    split
    · exact congrArg (fun z : Labels q S m m => z.tag i j) ((lift b S).natural u x.val)
    rfl
  start _ := Labels.ext rfl fun _ _ => rfl
  finish _ := Labels.ext rfl fun _ _ => rfl

theorem projection_equiv (k : KanFibration q) (s : Function.Surjective (@q.app 0)) (S : Shape C) :
    HEquiv ((projection q).val S) :=
  let b := Pasting.Transport.anchors k s
  ⟨lift b S,.step (motion b S),.refl _⟩

theorem descent (k : KanFibration q) (s : Function.Surjective (@q.app 0))
    (a : Repetition.Adequate T) (h : InjectiveFibrant T) (v : Sweep.Receives T) :
    HEquiv ((forget q).into T) :=
  (Entire.into_equiv (f := projection q) (projection_equiv k s) h).comp (inclusion q a h v)

end Change

end
end Unital

end Positive
end WeakUnits.Theta
