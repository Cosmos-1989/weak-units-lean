module
public import WeakUnits.CoproductMaps

@[expose] public section

/-! # Empty mixed strings and strict fibres inside one summand -/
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

open Tuple (fixed_iff)

def Single (E : I → Pre (delta C)) (z : Tuple.Points (fullSum E) k) :=
  ∃ i, ∃ u : Tuple.Points (E i) k, z = Tuple.send (includeSum E i) u

theorem single_iff (z : Tuple.Points (fullSum E) k) :
    Single E z ↔ ∃ i, ∀ j, (z j).1 = i := by
  constructor
  · rintro ⟨i,u,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  rintro ⟨i,h⟩
  have a (j) : ∃ x, z j = Sigma.mk i x := by
    rw [← h j]
    exact ⟨(z j).2,rfl⟩
  exact ⟨i,fun j => (a j).choose,funext fun j => (a j).choose_spec⟩

theorem single_of_simplex {z : Tuple.Points (fullSum E) k}
    (a : ((Tuple.fibre (fullSum E) z).obj t).obj m) : Single E z :=
  (single_iff z).mpr ⟨a.val.1,fun j => (congrArg Sigma.fst (fixed_iff.mp a.property j)).symm⟩

theorem single_send (f : ∀ i, Transform (E i) (F i)) (z : Tuple.Points (fullSum E) k) :
    Single F (Tuple.send (induced f) z) ↔ Single E z :=
  (single_iff _).trans (single_iff z).symm

theorem inclusion (E : I → Pre (delta C)) (i : I) (u : Tuple.Points (E i) k) (x : C.Obj) :
    TrivialFibration ((Tuple.induced (includeSum E i) u).val x) := by
  apply TrivialFibration.of_bijective
  · intro m a b e
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)
  rintro m ⟨⟨j,a⟩,h⟩
  have e : j = i := congrArg Sigma.fst (fixed_iff.mp h 0)
  subst j
  exact ⟨⟨a,fixed_iff.mpr fun l => eq_of_heq (Sigma.mk.inj (fixed_iff.mp h l)).2⟩,
    Subtype.ext rfl⟩

theorem mixed (f : ∀ i, Transform (E i) (F i)) {z : Tuple.Points (fullSum E) k}
    (h : ¬Single E z) (x : C.Obj) :
    TrivialFibration ((Tuple.induced (induced f) z).val x) :=
  TrivialFibration.of_bijective (fun _ a _ _ => (h (single_of_simplex a)).elim)
    (fun _ b => (h ((single_send f z).mp (single_of_simplex b))).elim)

theorem tuples {f : ∀ i, Transform (E i) (F i)} (h : ∀ i, OnTuples (f i)) :
    OnTuples (induced f) := by
  intro k z x
  by_cases s : Single E z
  · obtain ⟨i,u,rfl⟩ := s
    exact HEquiv.cancel_left (HEquiv.of_trivial (inclusion E i u x))
      ((h i u x).comp (HEquiv.of_trivial (inclusion F i (Tuple.send (f i) u) x)))
  exact HEquiv.of_trivial (mixed f s x)

end Coproducts
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
