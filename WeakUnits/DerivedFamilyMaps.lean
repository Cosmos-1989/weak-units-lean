module
public import WeakUnits.CompletedMappingSpaces

@[expose] public section

/-! # Small products and disjoint unions tested by completed mapping spaces -/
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


namespace Derived
open Assembly (fullProd fullSum gather project includeSum)
open Pasting.Families (pi)
open Rezk.Kan.Enriched.Reflection (out_equiv)
variable {I : Type} {R S : I → Pre (product (n+1))}

def toProduct (U : Pre (product (n+1))) (R : I → Pre (product (n+1))) :
    Map (maps U (fullProd R)) (pi fun i => maps U (R i)) :=
  ((Products.comparison R).out (obj U)).thenMap (projectAll _).to

def fromSum (R : I → Pre (product (n+1))) (V : Pre (product (n+1))) :
    Map (maps (fullSum R) V) (pi fun i => maps (R i) V) :=
  ((Coproducts.comparison R).into (obj V)).thenMap (Assembly.fullMaps _ _).to

theorem products (U : Pre (product (n+1))) (d : ∀ i, Input (R i)) :
    HEquiv (toProduct U R) :=
  (out_equiv (Products.compare d) (fold (inner (Products.input d))).injective
    (Products.completes d).target.injective _).comp (HEquiv.of_iso (projectAll _))

theorem coproducts (d : ∀ i, Input (R i)) (e : Input V) :
    HEquiv (fromSum R V) :=
  (Entire.into_equiv (Coproducts.compare d) (fold (inner e)).injective).comp
    (HEquiv.of_iso (Assembly.fullMaps _ _))

theorem project_value {E : I → Pre C} {X T : Pre C} (a : ∀ i, Transform X (E i))
    (t : (T.maps X).obj k) (i : I) :
    (((gather a).out T).thenMap (projectAll T).to).app t i = ((a i).out T).app t := rfl

theorem inject_value {E : I → Pre C} {X T : Pre C} (a : ∀ i, Transform (E i) X)
    (t : (X.maps T).obj k) (i : I) :
    (((Assembly.Sums.casesMap a).into T).thenMap (Assembly.fullMaps E T).to).app t i =
      ((a i).into T).app t := rfl

theorem project_at (t : (maps U (fullProd R)).obj k) (i : I) :
    (toProduct U R).app t i = (post (project R i) U).app t :=
  project_value (fun i => map (project R i)) t i

theorem inject_at (t : (maps (fullSum R) V).obj k) (i : I) :
    (fromSum R V).app t i = (pre (includeSum R i) V).app t :=
  inject_value (fun i => map (includeSum R i)) t i

end Derived
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
