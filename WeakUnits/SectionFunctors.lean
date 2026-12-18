module
public import WeakUnits.SectionObjects

@[expose] public section

/-! # The relative diagrams of realized representatives and marked bridges -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement

open Representative (W₄ Morphism)
open Theta.Positive Theta.Positive.Realization
open Ordinary (RelFun)
variable {a : W₄ X} {b : W₄ Y} {c : W₄ Z} {f : Transform X Y} {g : Transform Y Z}

def realization : RelFun models models where
  obj x := ⟨_,admits_realization x.property⟩
  map {x y} f := (lift x.property y.property f).realized (unital _ _ _)
  one x := Morphism.realized_id (lift_id x.property) _
  mul {x y z} f g := Morphism.realized_seq _ _ _ _ (lift_seq x.property y.property z.property f g) _
  weak {x y} f h := (lift x.property y.property f).realized_equiv _
    (complete _).complete (complete _).complete (weak_target _ _ f h)

def bridge : RelFun models models where
  obj x := ⟨_,admits_bridge x.property⟩
  map {x y} f := (lift x.property y.property f).auxiliary (unital _ _ _)
  one x := Morphism.auxiliary_id (lift_id x.property) _
  mul {x y z} f g := Morphism.auxiliary_seq _ _ _ _ (lift_seq x.property y.property z.property f g) _
  weak {x y} f h := (lift x.property y.property f).auxiliary_equiv _
    (complete _).complete (complete _).complete (weak_target _ _ f h)

abbrev diagram (f : RelFun models models) := Ordinary.restrict f (fun _ => True)
open Ordinary (Leg)

def first : Leg (diagram bridge) (diagram realization) where
  atObj x := send (representative x.property).firstLeg
  we x := (representative x.property).first_pointwise
  square e _ := (lift e.a.property e.b.property e.arrow).first_natural (unital _ _ _)

def second : Leg (diagram bridge) (diagram markedReplacement) where
  atObj x := (representative x.property).rightLeg (complete _).complete
  we x := ((representative x.property).zigzag_equivalence (complete _).complete).2.1
  square e _ := (lift e.a.property e.b.property e.arrow).second_natural
    (unital _ _ _) (complete _).complete (complete _).complete

def third : Leg (diagram replacement) (diagram markedReplacement) where
  atObj x := Lambda.unit (obj x.val)
  we x := Lambda.pointwise (complete x.val)
  square e _ := (Lambda.natural (map e.arrow)).symm

def fourth : Leg (diagram (.identity models)) (diagram replacement) where
  atObj x := unit x.val
  we x := compared x.property
  square e _ := (natural e.arrow).symm
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
