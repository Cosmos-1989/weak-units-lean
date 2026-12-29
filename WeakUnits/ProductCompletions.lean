module
public import WeakUnits.ProductTupleMaps
public import WeakUnits.UniversalDKInclusions

@[expose] public section

/-! # Completion commutes with arbitrary small products -/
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


namespace Products
open Assembly (fullProd project gather)
variable {I : Type} {E F : I → Pre (delta C)}

open Tamsamani.Coordinates.Completion (Universal Local)
open SmallObject (Mono)
variable {R S : I → Pre (product (n+1))}

theorem mono {E F : I → Pre C} {f : ∀ i, Transform (E i) (F i)}
    (h : ∀ i, Mono (f i)) : Mono (induced f) :=
  fun x m _ _ eq => funext fun i => h i x m (congrFun eq i)

theorem preserves {f : ∀ i, Transform (R i) (S i)} (h : ∀ i, Completes (f i)) :
    Completes (induced f) :=
  ⟨reduced (fun i => (h i).source),Fold.products (fun i => (h i).target),
    tuples (fun i => (h i).source.fibrant) (fun i => (h i).target.injective)
      (fun i => (h i).tuples),
    onto (fun i => (h i).target.injective) (fun i => (h i).objects)⟩

def insert (R : I → Pre (product (n+1))) :
    Transform (fullProd R) (fullProd (fun i => obj (R i))) := induced fun i => η (R i)

theorem completes (d : ∀ i, Input (R i)) : Completes (insert R) :=
  preserves fun i => Completes.unit (d i)

theorem input (d : ∀ i, Input (R i)) : Input (fullProd R) := (completes d).input

theorem universal (d : ∀ i, Input (R i)) : Universal (insert R) :=
  (completes d).universal (mono fun i => Multi.OuterStep.mono (R i))

def comparison (R : I → Pre (product (n+1))) :
    Transform (obj (fullProd R)) (fullProd (fun i => obj (R i))) :=
  gather fun i => map (project R i)

theorem triangle (R : I → Pre (product (n+1))) :
    (η (fullProd R)).thenMap (comparison R) = insert R :=
  Transform.ext fun x _ t => funext fun i =>
    SmallObject.apply_eq (x := x) (Multi.OuterStep.natural (project R i)) t

theorem compare (d : ∀ i, Input (R i)) : Theory.Pointwise (comparison R) :=
  (completes d).compare _ (triangle R)

theorem natural (f : ∀ i, Transform (R i) (S i)) :
    (map (induced f)).thenMap (comparison S) =
      (comparison R).thenMap (induced fun i => map (f i)) := by
  exact Transform.ext fun x _ t => funext fun i => SmallObject.apply_eq (x := x)
    ((Multi.OuterStep.map_comp (induced f) (project S i)).symm.trans
      (Multi.OuterStep.map_comp (project R i) (f i))) t

theorem dk (d : ∀ i, Input (R i)) (e : ∀ i, Input (S i))
    {f : ∀ i, Transform (R i) (S i)} (h : ∀ i, Test (e i) (f i)) :
    Test (input e) (induced f) := by
  apply (completion_iff (input d) (input e) _).mpr
  have w := equiv (fun i => (fold (inner (d i))).injective)
    (fun i => (fold (inner (e i))).injective)
    (f := fun i => map (f i)) (fun i => (completion_iff (d i) (e i) _).mp (h i))
  have a : Theory.Pointwise ((map (induced f)).thenMap (comparison S)) := by
    rw [natural]
    exact fun x => (compare d x).comp (w x)
  exact fun x => HEquiv.cancel_right (compare e x) (a x)

end Products
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
