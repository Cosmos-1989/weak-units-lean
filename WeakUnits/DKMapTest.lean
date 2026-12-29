module
public import WeakUnits.DKCompletionCriterion
public import WeakUnits.TamMappingTests

@[expose] public section

/-! # Mapping into every complete target detects exactly Dwyer–Kan equivalences -/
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


open Tamsamani.Coordinates.Completion (Local between)

theorem universal (U : Pre (product (n+1))) (k : Fold (n+1) W) :
    TrivialFibration ((η U).into W) :=
  Multi.OuterStep.universal U k

theorem local_square {U V R S : Pre (product k)}
    (f : Transform U V) (g : Transform R S) (a : Transform U R) (b : Transform V S)
    (u : Local a) (v : Local b) (eq : a.thenMap g = f.thenMap b) :
    Local f ↔ Local g := by
  have e (W : Pre (product k)) :
      (b.into W).thenMap (f.into W) = (g.into W).thenMap (a.into W) :=
    congrArg (fun p => p.into W) eq.symm
  constructor
  · intro h W t
    apply HEquiv.cancel_right (u t)
    rw [← e]
    exact (v t).comp (h t)
  intro h W t
  apply HEquiv.cancel_left (v t)
  rw [e]
  exact (h t).comp (u t)

theorem local_unit (U : Pre (product (n+1))) : Local (η U) :=
  fun {_} k => HEquiv.of_trivial (universal U k)

theorem local_iff (f : Transform U V) : Local f ↔ Local (map f) :=
  local_square f (map f) (η U) (η V) (local_unit U) (local_unit V) (Multi.OuterStep.natural f)

theorem mapping_iff (d : Input U) (e : Input V) (f : Transform U V) :
    Test e f ↔ ∀ {T : Pre (product (n+1))}, Fold (n+1) T → HEquiv (f.into T) :=
  (completion_iff d e f).trans
    ((local_iff f).trans (between (fold (inner d)) (fold (inner e)) (map f))).symm

theorem levelwise (d : Input U) (e : Input V) (f : Transform U V) (w : Theory.Pointwise f) :
    Test e f :=
  (mapping_iff d e f).mpr fun {_} k => Entire.into_equiv w k.injective

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
