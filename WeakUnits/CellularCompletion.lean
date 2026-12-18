module
public import WeakUnits.ErasureMaps
public import WeakUnits.SpecifiedCompletion
public import WeakUnits.StepLabelling

@[expose] public section

/-! # An algebraic complete replacement supplies the specified attachments in each dimension -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

variable {P : Shapes C I} {R : Layers A P} {U : Fillers P T} {a : Label A T}


open SmallObject Positive.Entire Positive.Realization
open Positive.Realization.Completion.Specified (choose)
noncomputable section
variable {n : Nat} {X Y : Pre (theta n)} {B : Type} {D : Shapes (theta n) I}

def Shapes.test (P : Shapes C I) (i : I) : Test C :=
  ⟨_,_,Core.partMap (top (P.rim i)),Core.mono _⟩

theorem Shapes.local (k : ∀ i, SegalTest (D.rim i) (full _)) (i : I) :
    Local (D.test i).inc :=
  fun _ c => Pasting.HEquiv.of_trivial ((Core.restrict_iff (top (D.rim i))).mpr
    (SegalTest.trivial (k i) (top (D.rim i)) c.fibrant))

namespace Choice
variable (J : B → Test (theta n))
open Completion.Specified (obj map)

def Includes (D : Shapes (theta n) I) := ∀ i, ∃ b, J b = D.test i

def pick (W : Test (theta n)) (b : B) (e : J b = W) (t : Transform W.src (obj J X)) :
    Transform W.dst (obj J X) := by
  subst W
  exact choose J b t

theorem agrees (W : Test (theta n)) (b : B) (e : J b = W) (t : Transform W.src (obj J X)) :
    W.inc.thenMap (pick J W b e t) = t := by
  subst W
  exact Completion.Specified.restrict_choice J _ _

theorem carries (f : Transform X Y) (W : Test (theta n)) (b : B) (e : J b = W)
    (t : Transform W.src (obj J X)) :
    (pick J W b e t).thenMap (map J f) = pick J W b e (t.thenMap (map J f)) := by
  subst W
  exact Completion.Specified.preserve _ _ _ _

variable (k : Includes J D)

def take (i : I) (t : Transform (D.test i).src (obj J X)) :=
  pick J _ (k i).choose (k i).choose_spec t

def fillers (X : Pre (theta n)) : Fillers D ((obj J X).level 0) where
  extend i a := ((take J k i a.map.fromVertices).level 0).onPart.flatten
  agrees := by
    intro i a x s h
    have u := agrees J _ _ (k i).choose_spec (X := X) a.map.fromVertices
    have v := congrArg (fun q => Transform.level q 0) u
    exact congrArg (fun q => NatMap.app q (x := x) (⟨s,h⟩ : (D.rim i).asPre.obj x))
      (v.trans (NatMap.at_vertices a.map))

end Choice
end
end Cellular
end WeakUnits.Theta
