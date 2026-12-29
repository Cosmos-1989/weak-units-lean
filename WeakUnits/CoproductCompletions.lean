module
public import WeakUnits.CoproductTupleFibres

@[expose] public section

/-! # Disjoint unions of completions and the coproduct comparison -/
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


namespace Coproducts
open Assembly (fullSum includeSum)
open Assembly.Sums (casesMap)
open Tamsamani.Coordinates.Completion (Universal Local)
open SmallObject (Mono)
variable {I : Type} {E F : I → Pre (delta C)} {R S : I → Pre (product (n+1))}

theorem preserves {f : ∀ i, Transform (R i) (S i)} (h : ∀ i, Completes (f i)) :
    Completes (induced f) :=
  ⟨reduced (fun i => (h i).source),closed (fun i => (h i).target),
    tuples (fun i => (h i).tuples),onto (fun i => (h i).objects)⟩

def insert (R : I → Pre (product (n+1))) :
    Transform (fullSum R) (fullSum (fun i => obj (R i))) := induced fun i => η (R i)

theorem completes (d : ∀ i, Input (R i)) : Completes (insert R) :=
  preserves fun i => Completes.unit (d i)

theorem input (d : ∀ i, Input (R i)) : Input (fullSum R) := (completes d).input

theorem universal (d : ∀ i, Input (R i)) : Universal (insert R) :=
  (completes d).universal (mono fun i => Multi.OuterStep.mono (R i))

def comparison (R : I → Pre (product (n+1))) :
    Transform (fullSum (fun i => obj (R i))) (obj (fullSum R)) :=
  casesMap fun i => map (includeSum R i)

theorem triangle (R : I → Pre (product (n+1))) :
    (insert R).thenMap (comparison R) = η (fullSum R) :=
  Transform.ext fun x _ t =>
    SmallObject.apply_eq (x := x) (Multi.OuterStep.natural (includeSum R t.1)) t.2

theorem compare (d : ∀ i, Input (R i)) : Theory.Pointwise (comparison R) :=
  (completes d).reverse _ (triangle R)

theorem cases_natural {E F : I → Pre C} {X Y : Pre C} (a : ∀ i, Transform (E i) X)
    (b : ∀ i, Transform (F i) Y) (f : ∀ i, Transform (E i) (F i)) (g : Transform X Y)
    (h : ∀ i, (a i).thenMap g = (f i).thenMap (b i)) :
    (casesMap a).thenMap g = (induced f).thenMap (casesMap b) :=
  Transform.ext fun x _ t => SmallObject.apply_eq (x := x) (h t.1) t.2

theorem natural_at (f : ∀ i, Transform (R i) (S i)) (i : I) :
    (map (includeSum R i)).thenMap (map (induced f)) =
      (map (f i)).thenMap (map (includeSum S i)) := by
  have sq : (includeSum R i).thenMap (induced f) = (f i).thenMap (includeSum S i) := rfl
  rw [← Multi.OuterStep.map_comp,← Multi.OuterStep.map_comp,sq]

theorem natural (f : ∀ i, Transform (R i) (S i)) :
    (comparison R).thenMap (map (induced f)) =
      (induced fun i => map (f i)).thenMap (comparison S) :=
  cases_natural (fun i => map (includeSum R i)) (fun i => map (includeSum S i))
    (fun i => map (f i)) (map (induced f)) (natural_at f)

theorem local_maps {E F : I → Pre (product n)} {f : ∀ i, Transform (E i) (F i)}
    (h : ∀ i, Local (f i)) : Local (induced f) := by
  intro T t
  have w := Pasting.Families.equiv (f := fun i => (f i).into T) (fun i => h i t)
    (fun i => Entire.mapping_kan (F i) t.injective) (fun i => Entire.mapping_kan (E i) t.injective)
  exact HEquiv.cancel_right (HEquiv.of_iso (Assembly.fullMaps E T))
    ((HEquiv.of_iso (Assembly.fullMaps F T)).comp w)

theorem dk (d : ∀ i, Input (R i)) (e : ∀ i, Input (S i))
    {f : ∀ i, Transform (R i) (S i)} (h : ∀ i, Test (e i) (f i)) :
    Test (input e) (induced f) :=
  (mapping_iff (input d) (input e) _).mpr (local_maps fun i =>
    (mapping_iff (d i) (e i) _).mp (h i))

end Coproducts
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
