module
public import WeakUnits.DKMapTest

@[expose] public section

/-! # The Dwyer–Kan relative category with homs in complete iterated Segal spaces -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace DwyerKan
open Prolong.Full (axis AxisComplete axis_transport)
open CategoryObject (values values_good morphism)
variable {P : Inner C}

open Multi (Fold Onto OnHoms)
open Multi.OuterStep (obj map η fold unit_homs unit_onto)
open OverConstant (hom_objects rows_of_homs)
variable {U V W : Pre (product (n+1))}


def relative (n : Nat) : Relative.{1,0} where
  toCategory := (Multi.diagrams (Input (n := n))).toCategory
  weak {_ Y} f := Test Y.property f

theorem laws (n : Nat) : Rezk.WeakLaws (relative n) where
  compose {X Y Z} {f g} a b :=
    (mapping_iff X.property Z.property _).mpr fun {_} k =>
      ((mapping_iff Y.property Z.property g).mp b k).comp
        ((mapping_iff X.property Y.property f).mp a k)
  cancel {X Y Z} {f g} b c :=
    (mapping_iff X.property Y.property f).mpr fun {_} k =>
      HEquiv.cancel_left ((mapping_iff Y.property Z.property g).mp b k)
        ((mapping_iff X.property Z.property (Transform.thenMap f g)).mp c k)

theorem ids (n : Nat) : Rezk.Kan.MG.Ids (relative n) :=
  fun X => levelwise X.property X.property _ (Theory.model_ids _ X)

def realize (n : Nat) : RelFun (relative n) (Multi.diagrams (Fold (n+1))) where
  obj X := ⟨obj X.val,fold (inner X.property)⟩
  map f := map f
  one X := Multi.OuterStep.map_id X.val
  mul f g := Multi.OuterStep.map_comp f g
  weak {X Y} f := (completion_iff X.property Y.property f).mp

def includeComplete (n : Nat) : RelFun (Multi.diagrams (Fold (n+1))) (relative n) where
  obj X := ⟨X.val,((hom_objects _ _).mp X.property).1⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := levelwise ((hom_objects _ _).mp X.property).1
    ((hom_objects _ _).mp Y.property).1 f

def embedding (n : Nat) : RelFun (categories (Inner.complete 0 n)) (relative n) where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := levelwise X.property Y.property f

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
