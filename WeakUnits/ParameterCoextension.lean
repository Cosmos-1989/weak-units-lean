module
public import WeakUnits.ParameterEvaluation
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # A two-sided comparison of the parameter categories with the original relative category -/

namespace WeakUnits.Theta.Positive.Parameters
open Site SmallObject Entire
open Pasting (Simp Arrow Map simplex HEquiv TrivialFibration)
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {X Y Z T : Pre C} {K L : Simp}
  {m k n : Nat}

open Ordinary (Relative RelFun Change Zigzag)
open Rect.Multi (diagrams)

def lift (f : Maps K X Y) : Transform (X.cotensor K) (Y.cotensor K) where
  val x := {
    app s := {
      app u := (f.val x).app (s.app u,u.1)
      natural a u :=
        (congrArg (fun z => (f.val x).app (z,K.act a u.1)) (s.natural a u)).trans
          ((f.val x).natural a (s.app u,u.1)) }
    natural _ _ := rfl }
  natural i s := Pasting.Map.ext fun u => f.natural i (s.app u,u.1)

theorem sample_lift (v : K.obj 0) (f : Maps K X Y) :
    (lift f).thenMap (sample v Y) = (sample v X).thenMap (atVertex v f) := rfl

variable (P : Theory M)

def expand (n : Nat) : RelFun (family M (simplex n)) (diagrams M) where
  obj A := ⟨A.val.cotensor _,cotensor P A.property _⟩
  map := lift
  one _ := rfl
  mul _ _ := rfl
  weak {A B} _ w x :=
    let v : (simplex n).obj 0 := Arrow.pick 0
    HEquiv.cancel_right (sample_weak v B.val x) ((sample_weak v A.val x).comp (w v x))

def toPower (n : Nat) : Change (.identity _) ((enter M (simplex n)).follow (expand P n)) where
  val A := unit _ A.val
  weak A := unit_weak _ A.val
  natural f := Transform.ext fun x _ t => Pasting.Map.ext fun u => ((f.val x).natural u.2 t).symm

def fromPower (n : Nat) : Change ((expand P n).follow (enter M (simplex n))) (.identity _) where
  val A := value _ A.val
  weak A v := sample_weak v A.val
  natural _ := rfl

theorem paired (n : Nat) : Ordinary.DiagramInverses (enter M (simplex n)) (expand P n) :=
  ⟨fun _ u => (Zigzag.step (toPower P n)).pre u,.rev (.step (fromPower P n))⟩

theorem localize (n : Nat) :
    Ordinary.LocalizedInverses (enter M (simplex n)) (expand P n) :=
  (paired P n).localize_both (Theory.model_laws M) (laws M _)
    (Theory.model_ids M) (ids M _)

include P in
theorem nerve (n : Nat) : Rezk.VerticalEquivalence (Rezk.nerveMap (enter M (simplex n))) :=
  Rezk.relative_nerve (Theory.model_laws M).compose (laws M _).compose
    (Zigzag.step (toPower P n)).global_chain
    (Zigzag.rev (.step (fromPower P n))).global_chain

end
end WeakUnits.Theta.Positive.Parameters
