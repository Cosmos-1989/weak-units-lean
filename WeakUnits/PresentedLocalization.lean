module
public import WeakUnits.AmbientTheta
public import WeakUnits.PresentedReflection

@[expose] public section

/-! # Two-sided localization at the maps tested by the presented models -/

namespace WeakUnits.Theta.Positive
open Site SmallObject Entire
open Pasting (Simp Map SimpIso Arrow TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {M N : Pre C → Prop} {X Y Z T : Pre C}

namespace Theory
variable (P : Theory M)

open Ordinary (Relative RelFun Change Zigzag DiagramInverses LocalizedInverses)
open Rezk (WeakLaws)
open Rezk.Kan.MG (Ids)
open Rect.Multi (diagrams)

def ambient (M : Pre C → Prop) : Relative.{1,0} where
  Obj := Pre C
  Hom := Transform
  one := Transform.id
  mul := Transform.thenMap
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak := Local M

theorem laws (M : Pre C → Prop) : WeakLaws (ambient M) where
  compose h k _ t := (k _ t).comp (h _ t)
  cancel h k _ t := HEquiv.cancel_left (h _ t) (k _ t)

theorem ids (M : Pre C → Prop) : Ids (ambient M) := fun _ _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem model_laws (M : Pre C → Prop) : WeakLaws (diagrams M) where
  compose h k x := (h x).comp (k x)
  cancel h k x := HEquiv.cancel_right (h x) (k x)

theorem model_ids (M : Pre C → Prop) : Ids (diagrams M) := fun _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

def reflection : RelFun (ambient M) (diagrams M) where
  obj A := ⟨P.obj A,P.model A⟩
  map f := P.map f
  one := P.map_id
  mul := P.map_seq
  weak f := (P.detects f).mp

def inclusion : RelFun (diagrams M) (ambient M) where
  obj A := A.val
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := P.of_pointwise h

def extend : Change (.identity (ambient M)) (P.reflection.follow P.inclusion) where
  val A := P.unit A
  weak := P.unit_local
  natural f := (P.natural f).symm

def restrict : Change (.identity (diagrams M)) (P.inclusion.follow P.reflection) where
  val A := P.unit A.val
  weak A := P.on_model A.property
  natural f := (P.natural f).symm

theorem inverse : DiagramInverses P.reflection P.inclusion :=
  ⟨fun _ u => (Zigzag.step P.extend).pre u,.step P.restrict⟩

theorem reverse : DiagramInverses P.inclusion P.reflection :=
  ⟨fun _ u => (Zigzag.step P.restrict).pre u,.step P.extend⟩

theorem localized : LocalizedInverses P.reflection P.inclusion :=
  P.inverse.localize_both (laws M) (model_laws M) (ids M) (model_ids M)

def weaken (e : ∀ T, M T → N T) : RelFun (ambient N) (ambient M) where
  obj X := X
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w T k := w T (e T k)

def forget (e : ∀ T, M T → N T) : RelFun (diagrams M) (diagrams N) where
  obj X := ⟨X.val,e X.val X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w

theorem absorption (Q : Theory N) (e : ∀ T, M T → N T) (X : Pre C) :
    Pointwise (P.map (Q.unit X)) :=
  (P.detects _).mp fun T k => Q.unit_local X T (e T k)

def absorb (Q : Theory N) (e : ∀ T, M T → N T) :
    Change ((weaken e).follow P.reflection)
      (Q.reflection.follow ((Q.inclusion.follow (weaken e)).follow P.reflection)) where
  val X := P.map (Q.unit X)
  weak := P.absorption Q e
  natural f := (P.map_seq f (Q.unit _)).symm.trans ((congrArg P.map (Q.natural f).symm).trans
    (P.map_seq _ _))

end Theory
end
end WeakUnits.Theta.Positive
