module
public import WeakUnits.FrameLifting
public import WeakUnits.PathObjectKan

@[expose] public section

/-! # Evaluation on the identity simplex and tensoring a representable -/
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

open Pasting (SimpIso functions)
abbrev represented (x : C.Obj) := (yo (C := C) x).const

def evaluate (x : C.Obj) (T : Pre C) : Map ((represented x).maps T) (T.obj x) where
  app r := (r.val x).app (C.unit x,Arrow.ident _)
  natural u r := (r.val x).natural u (C.unit x,Arrow.ident _)

def element (x : C.Obj) (T : Pre C) : Map (T.obj x) ((represented x).maps T) where
  app t :=
    { val := fun _ => ⟨fun s => (T.act s.1).app ((T.obj x).act s.2 t),
        fun u s => (congrArg (T.act s.1).app ((T.obj x).comp u s.2 t).symm).trans
          ((T.act s.1).natural u _)⟩
      natural := fun f s => (T.comp f s.1 _).symm }
  natural u t := Transform.ext fun _ _ s => congrArg (T.act s.1).app ((T.obj x).comp s.2 u t)

def yoneda (x : C.Obj) (T : Pre C) : SimpIso ((represented x).maps T) (T.obj x) where
  to := evaluate x T
  inv := element x T
  left := by
    intro n r
    apply Transform.ext
    rintro y m ⟨f,u⟩
    exact (congrArg (T.act f).app ((r.val x).natural u (C.unit x,Arrow.ident _)).symm).trans
      ((r.natural f (C.unit x,u)).symm.trans
        (congrArg (fun g => (r.val y).app (m := m) (g,u)) (C.right f)))
  right t := (T.ident _).trans ((T.obj x).ident t)

def atShape (x : C.Obj) (K : Simp) (T : Pre C) :
    SimpIso (((represented x).tensor K).maps T) (functions K (T.obj x)) where
  to :=
    { app := fun r => ⟨fun t => (r.val x).app ((C.unit x,t.1),t.2),
        fun u t => (r.val x).natural u ((C.unit x,t.1),t.2)⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun r =>
        { val := fun _ => ⟨fun t => (T.act t.1.1).app (r.app (t.1.2,t.2)),
            fun u t => (congrArg (T.act t.1.1).app (r.natural u (t.1.2,t.2))).trans
              ((T.act t.1.1).natural u _)⟩
          natural := fun f t => (T.comp f t.1.1 _).symm }
      natural := fun _ _ => rfl }
  left r := Transform.ext fun y m t =>
    (r.natural t.1.1 ((C.unit x,t.1.2),t.2)).symm.trans
      (congrArg (fun g => (r.val y).app (m := m) ((g,t.1.2),t.2)) (C.right _))
  right _ := Pasting.Map.ext fun _ => T.ident _

end
end Entire
end Positive
end WeakUnits.Theta
