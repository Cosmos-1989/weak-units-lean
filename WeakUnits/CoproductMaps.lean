module
public import WeakUnits.UniversalDKInclusions
public import WeakUnits.FoldedSummands
public import WeakUnits.FoldedProducts
public import WeakUnits.TamObjectUnit
public import WeakUnits.SumPresentations
public import WeakUnits.IndexedCoproducts

@[expose] public section

/-! # Tagged diagrams and disjoint unions of complete objects -/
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

def induced {E F : I → Pre C} (f : ∀ i, Transform (E i) (F i)) :
    Transform (fullSum E) (fullSum F) := casesMap fun i => (f i).thenMap (includeSum F i)

theorem mono {E F : I → Pre C} {f : ∀ i, Transform (E i) (F i)}
    (h : ∀ i, Mono (f i)) : Mono (induced f) := by
  rintro x m ⟨i,a⟩ ⟨j,b⟩ w
  have e : i = j := congrArg Sigma.fst w
  subst j
  exact congrArg (Sigma.mk i) (h i x m (eq_of_heq (Sigma.mk.inj w).2))

theorem equiv {E F : I → Pre C} (d : ∀ i, InjectiveFibrant (E i))
    (e : ∀ i, InjectiveFibrant (F i)) {f : ∀ i, Transform (E i) (F i)}
    (h : ∀ i, Theory.Pointwise (f i)) : Theory.Pointwise (induced f) :=
  fun t => Pasting.Families.add_equiv (f := fun i => (f i).val t)
    (fun i => h i t) (fun i => Site.object_kan (d i) t) (fun i => Site.object_kan (e i) t)

open Assembly.Sums (putAll select select_put factor)
theorem closed {E : I → Pre (product n)} (d : ∀ i, Fold n (E i)) : Fold n (fullSum E) :=
  Fold.retract (putAll E (Multi.firstGrid n)) (Assembly.Sums.select E)
    (Transform.ext (select_put E (Multi.firstGrid n)))
    (Fold.products (E := factor E) (fun
      | none => Tamsamani.Coordinates.Completion.disc_fold _ _
      | some j => d j.val))

theorem reduced (d : ∀ i, Reduced (R i)) : Reduced (fullSum R) :=
  ⟨Multi.sum_injective (n := n+1) (E := R) fun i => (d i).fibrant,fun t =>
    Pasting.Families.add_equiv (f := fun i => Fixed.constant (rows (R i)) t)
      (fun i => (d i).zero t) (fun i => Site.object_kan (d i).fibrant (0,(product n).pt))
      (fun i => Site.object_kan (d i).fibrant (0,t))⟩

theorem onto {f : ∀ i, Transform (R i) (S i)} (h : ∀ i, Onto (f i)) :
    Onto (induced f) := by
  rintro ⟨i,y⟩
  obtain ⟨x,e⟩ := h i y
  exact ⟨⟨i,x⟩,congrArg ((includeSum S i).val (0,(product n).pt)).components e⟩

end Coproducts
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
