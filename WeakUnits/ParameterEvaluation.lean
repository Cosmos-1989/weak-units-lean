module
public import WeakUnits.ParameterCategory
public import WeakUnits.FibreLifting
public import WeakUnits.FunctionHomotopy

@[expose] public section

/-! # The simplex coaugmentation and evaluation equivalences at every vertex -/

namespace WeakUnits.Theta.Positive.Parameters
open Site SmallObject Entire
open Pasting (Simp Arrow Map simplex HEquiv TrivialFibration)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {X Y Z T : Pre C} {K L : Simp}
  {m k n : Nat}

open Ordinary (Relative RelFun Change Zigzag)
open Rect.Multi (diagrams)

def unit (K : Simp) (X : Pre C) : Transform X (X.cotensor K) :=
  Cotensor.transpose (const K (Transform.id _))

def value (K : Simp) (X : Pre C) : Maps K (X.cotensor K) X :=
  Cotensor.evaluate (Transform.id _)

abbrev sample (v : K.obj 0) (X : Pre C) := atVertex v (value K X)

theorem retract (v : K.obj 0) (X : Pre C) :
    (unit K X).thenMap (sample v X) = Transform.id X :=
  Transform.ext fun x _ t => (X.obj x).ident t

def collapse (v : K.obj 0) : Map K K where
  app _ := K.constant v _
  natural u _ := (K.comp u (Arrow.drop _) v).symm

theorem composite (v : K.obj 0) (X : Pre C) (x) :
    ((sample v X).val x).thenMap ((unit K X).val x) =
      Pasting.Functions.pre (collapse v) (X.obj x) := by
  apply Pasting.Map.ext
  intro i f
  apply Pasting.Map.ext
  intro j t
  exact (f.natural t.2 (K.constant v i,Arrow.ident _)).symm.trans
    (congrArg (fun z => f.app (z,t.2)) (K.comp t.2 (Arrow.drop i) v))

def shrink (n : Nat) :
    Pasting.Homotopy (collapse ((Arrow.pick (0 : Fin (n+1))) : (simplex n).obj 0))
      (Pasting.identity (simplex n)) where
  run := Pasting.Lifting.shrink
  natural _ _ _ := rfl
  start _ := rfl
  finish _ := rfl

theorem unit_weak (n : Nat) (X : Pre C) (x) : HEquiv ((unit (simplex n) X).val x) := by
  let v : (simplex n).obj 0 := Arrow.pick 0
  refine ⟨(sample v X).val x,.of_eq (congrArg (fun f => Transform.val f x) (retract v X)),?_⟩
  rw [composite]
  exact .step (Pasting.Functions.path (shrink n) _)

theorem sample_weak (v : (simplex n).obj 0) (X : Pre C) (x) :
    HEquiv ((sample v X).val x) :=
  HEquiv.cancel_left (unit_weak n X x)
    (HEquiv.transport (.of_eq (congrArg (fun f => Transform.val f x) (retract v X)).symm)
      ⟨Pasting.identity _,.refl _,.refl _⟩)

end
end WeakUnits.Theta.Positive.Parameters
