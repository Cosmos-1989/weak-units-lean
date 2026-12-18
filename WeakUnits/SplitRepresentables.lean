module
public import WeakUnits.VertexCriterion
public import WeakUnits.SaturatedFibration
public import WeakUnits.MarkedVertices

@[expose] public section

/-! # Testing a split degeneracy on representable mapping spaces -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Saturation
variable (d : C.hom y x) (r : C.hom x y)
open Pasting (SimpIso Sub)
open Pasting.Degeneracy (project inject)

def rep (r : C.hom x y) : Transform (represented x) (represented y) where
  val _ := ⟨fun t => C.mul t r,fun _ _ => rfl⟩
  natural f t := C.assoc f t r

variable {d r}
theorem mono (e : C.mul r d = C.unit x) : Mono (rep r) := by
  intro z n a b h
  have inv (f : C.hom z x) : C.mul (C.mul f r) d = f := by rw [C.assoc,e,C.right]
  exact (inv a).symm.trans ((congrArg (fun f => C.mul f d) h).trans (inv b))

theorem retract (e : C.mul r d = C.unit x) (T : Pre C) (t : (T.obj x).obj n) :
    (T.act r).app ((T.act d).app t) = t :=
  (T.comp _ _ _).trans ((congrArg (fun f => (T.act f).app t) e).trans (T.ident _))

variable (d r) (T : Pre C)

theorem compat : ((rep r).into T).thenMap (evaluate x T) =
    (evaluate y T).thenMap (T.act r) := by
  apply Pasting.Map.ext
  intro n t
  exact (congrArg (fun f => (t.val x).app (m := n) (f,Arrow.ident n))
    ((C.left r).trans (C.right r).symm)).trans (t.natural r (C.unit _,Arrow.ident _))

theorem reduction :
    ((element y T).thenMap ((rep r).into T)).thenMap (evaluate x T) = T.act r := by
  have h := congrArg (fun q => (element y T).thenMap q) (compat r T)
  exact h.trans (Pasting.Map.ext fun t => congrArg (T.act r).app ((yoneda y T).right t))

theorem fibration (e : C.mul r d = C.unit x) (k : InjectiveFibrant T) :
    KanFibration (T.act r) := by
  rw [← reduction]
  exact Bar.Diagram.NatMap.kan_seq (Bar.Diagram.NatMap.kan_seq
    (Pasting.TrivialFibration.kan (yoneda y T).symm.trivial)
    (kan (mono e) k)) (Pasting.TrivialFibration.kan (yoneda x T).trivial)

def selected : Sub ((represented y).maps T) :=
  Pasting.Degeneracy.inverseImage (evaluate y T) (T.act d).saturation

theorem vertices : Frame.FullOnVertices (selected d T) := by
  intro n t u h
  exact (T.act d).reflects u ((evaluate y T).natural u t ▸ h)

def compare : SimpIso (selected d T).toSimp (T.act d).saturation.toSimp where
  to := ⟨fun t => ⟨(evaluate y T).app t.val,t.property⟩,
    fun u t => Subtype.ext ((evaluate y T).natural u t.val)⟩
  inv := ⟨fun t => ⟨(element y T).app t.val,
    show (T.act d).saturation.has ((evaluate y T).app ((element y T).app t.val)) from
      ((yoneda y T).right t.val).symm ▸ t.property⟩,fun u t => Subtype.ext ((element y T).natural u t.val)⟩
  left t := Subtype.ext ((yoneda y T).left t.val)
  right t := Subtype.ext ((yoneda y T).right t.val)

def proj := (selected d T).incl.thenMap ((rep r).into T)

theorem proj_eq :
    ((compare d T).to.thenMap (project (T.act d) (T.act r))).thenMap (element x T) = proj d r T := by
  apply Pasting.Map.ext
  intro n t
  have h := congrArg (fun g => Map.app (m := n) g t.val) (compat r T)
  exact (congrArg (element x T).app h.symm).trans ((yoneda x T).left (((rep r).into T).app t.val))

theorem fibration_iff :
    TrivialFibration (proj d r T) ↔ TrivialFibration (project (T.act d) (T.act r)) := by
  constructor
  · intro h
    have z : ((compare d T).inv.thenMap (proj d r T)).thenMap (evaluate x T) =
        project (T.act d) (T.act r) := Pasting.Map.ext fun t =>
      congrArg (fun p => Map.app p t.val) (reduction r T)
    rw [← z]
    intro Z U V i
    exact Pasting.TrivialFibration.seq
      (Pasting.TrivialFibration.seq (compare d T).symm.trivial h) (yoneda x T).trivial i
  intro h
  rw [← proj_eq]
  intro Z U V i
  exact Pasting.TrivialFibration.seq
    (Pasting.TrivialFibration.seq (compare d T).trivial h) (yoneda x T).symm.trivial i

end Saturation

end
end Entire
end Positive
end WeakUnits.Theta
