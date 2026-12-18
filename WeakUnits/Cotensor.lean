module
public import WeakUnits.FunctionComplex

@[expose] public section

/-! # Cotensors and the enriched adjunction in simplicial presheaves -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting (functions)
open Pasting.Functions (pre post)

def Pre.cotensor (T : Pre C) (K : Simp) : Pre C where
  obj x := functions K (T.obj x)
  act f := post K (T.act f)
  ident _ := Pasting.Map.ext fun _ => T.ident _
  comp f g _ := Pasting.Map.ext fun _ => T.comp f g _

def Pre.varyRight (T : Pre C) (i : Map K L) :
    Transform (T.cotensor L) (T.cotensor K) :=
  ⟨fun _ => pre i _,fun _ _ => rfl⟩

namespace Cotensor

def transpose (f : Transform (X.tensor K) T) : Transform X (T.cotensor K) where
  val x :=
    { app := fun t =>
        { app := fun a => (f.val x).app ((X.obj x).act a.2 t,a.1)
          natural := fun u a =>
            (congrArg (fun z => (f.val x).app (z,K.act u a.1)) ((X.obj x).comp u a.2 t).symm).trans
              ((f.val x).natural u ((X.obj x).act a.2 t,a.1)) }
      natural := fun u t => Pasting.Map.ext fun a =>
        congrArg (fun z => (f.val x).app (z,a.1)) ((X.obj x).comp a.2 u t) }
  natural := by
    intro x y n g t
    exact Pasting.Map.ext fun a =>
      (congrArg (fun z => (f.val x).app (z,a.1)) ((X.act g).natural a.2 t).symm).trans
        (f.natural g ((X.obj y).act a.2 t,a.1))

def evaluate (f : Transform X (T.cotensor K)) : Transform (X.tensor K) T where
  val x :=
    { app := fun t => ((f.val x).app t.1).app (t.2,Arrow.ident _)
      natural := by
        intro m n u t
        exact (congrArg (fun z : (functions K (T.obj x)).obj m => z.app (m := m)
          (K.act u t.2,Arrow.ident m)) ((f.val x).natural u t.1)).trans
          (((f.val x).app t.1).natural u (t.2,Arrow.ident n)) }
  natural := fun {x y n} g t => congrArg (fun z : (functions K (T.obj x)).obj n =>
    z.app (m := n) (t.2,Arrow.ident n)) (f.natural g t.1)

theorem right (f : Transform (X.tensor K) T) : evaluate (transpose f) = f :=
  Transform.ext fun x _ t => congrArg (fun z => (f.val x).app (z,t.2)) ((X.obj x).ident t.1)

theorem left (f : Transform X (T.cotensor K)) : transpose (evaluate f) = f :=
  Transform.ext fun x _ t => Pasting.Map.ext fun {m} a =>
    congrArg (fun z : (functions K (T.obj x)).obj m =>
      z.app (m := m) (a.1,Arrow.ident m)) ((f.val x).natural a.2 t)
end Cotensor
end WeakUnits.Theta
