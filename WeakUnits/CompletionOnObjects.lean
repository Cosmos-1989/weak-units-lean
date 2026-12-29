module
public import WeakUnits.EquivalenceOfLabels
public import WeakUnits.OuterUnitHoms
public import WeakUnits.OuterUniversal

@[expose] public section

/-! # The completion map identifies exactly the equivalent objects -/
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
abbrev Input (U : Pre (product (n+1))) := CategoryObject (Inner.complete 0 n) U

theorem inner (d : Input U) : Multi.InnerClosed U := ⟨d.regular,rows_of_homs d⟩

theorem result (d : Input U) : Input (obj U) :=
  ((hom_objects _ _).mp (fold (inner d))).1

theorem complete (d : Input U) : AxisComplete (obj U) :=
  ((hom_objects _ _).mp (fold (inner d))).2

theorem objects (d : Input U) (a b : Ob U) :
    Related d a b ↔ (axis (obj U) 0).cls (send (η U) a) = (axis (obj U) 0).cls (send (η U) b) :=
  (reflects d (result d) (f := η U) (unit_homs (inner d)) a b).trans
    (related_iff (result d) (complete d) _ _)

theorem cover_iff (d : Input V) (c : AxisComplete V) (f : Transform U V) :
    Essential d f ↔ Onto f :=
  forall_congr' fun y => exists_congr fun x => related_iff d c (send f x) y

theorem unit_dk (d : Input U) : Test (result d) (η U) :=
  ⟨(cover_iff _ (complete d) _).mpr (unit_onto (inner d)),unit_homs (inner d)⟩

theorem essential_completed (d : Input V) (f : Transform U V) :
    Essential d f ↔ Onto (f.thenMap (η V)) := by
  constructor
  · intro h y
    obtain ⟨v,r⟩ := unit_onto (inner d) y
    obtain ⟨u,q⟩ := h v
    exact ⟨u,((objects d _ _).mp q).trans r⟩
  intro h v
  obtain ⟨u,r⟩ := h (send (η V) v)
  exact ⟨u,(objects d _ _).mpr r⟩

theorem pre_onto {a : Transform U V} (o : Onto a) (b : Transform V W) :
    Onto (a.thenMap b) ↔ Onto b := by
  constructor
  · intro h w
    obtain ⟨u,l⟩ := h w
    exact ⟨send a u,l⟩
  intro h w
  obtain ⟨v,l⟩ := h w
  obtain ⟨u,p⟩ := o v
  exact ⟨u,(congrArg (b.val (0,(product n).pt)).components p).trans l⟩

theorem essential_iff (d : Input U) (e : Input V) (f : Transform U V) :
    Essential e f ↔ Onto (map f) := by
  rw [essential_completed,← Multi.OuterStep.natural]
  exact pre_onto (unit_onto (inner d)) _

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
