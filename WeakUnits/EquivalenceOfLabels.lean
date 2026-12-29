module
public import WeakUnits.ObjectEquivalenceTest

@[expose] public section

/-! # In a complete category object the labelled equivalence test detects components -/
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

abbrev Ob (X : Pre (delta C)) := (axis X 0).obj 0

abbrev Related (d : CategoryObject P X) (a b : Ob X) :=
  (Diagram.rows (values d) 0).Related a b

abbrev send (f : Transform X Y) : Ob X → Ob Y := (f.val (0,C.pt)).app

def FullyFaithful (f : Transform X Y) :=
  ∀ z : Tuple.Points X 1, ∀ x, HEquiv ((Tuple.induced f z).val x)

def Essential (d : CategoryObject P Y) (f : Transform X Y) :=
  ∀ y : Ob Y, ∃ x, Related d (send f x) y

def Test (d : CategoryObject P Y) (f : Transform X Y) := Essential d f ∧ FullyFaithful f

theorem related_in_family (d : CategoryObject P X) (a b : Ob X) :
    Related d a b ↔ (Bundle.rows (Split.family d.fibrant)).Related a b :=
  Rows.Mor.Weak.related_iff (Bundle.evaluate_weak (Split.family d.fibrant)) a b

theorem of_path (d : CategoryObject P X) {a b : Ob X} (h : (axis X 0).cls a = (axis X 0).cls b) :
    Related d a b :=
  (related_in_family d a b).mpr (Bundle.related_of_path (Split.based d.fibrant) h)

theorem related_iff (d : CategoryObject P X) (c : AxisComplete X) (a b : Ob X) :
    Related d a b ↔ (axis X 0).cls a = (axis X 0).cls b :=
  (related_in_family d a b).trans
    (Bundle.related_iff (Split.based d.fibrant)
      ((axis_transport (Split.forget X) (Split.pointwise d.fibrant d.zero)).mpr c) a b)

theorem preserved (d : CategoryObject P X) (e : CategoryObject P Y)
    (f : Transform X Y) {a b : Ob X} (h : Related d a b) :
    Related e (send f a) (send f b) :=
  (Diagram.induced (morphism d e f) 0).related h

theorem on_strings (d : CategoryObject P X) (e : CategoryObject P Y)
    {f : Transform X Y} (h : FullyFaithful f) :
    (Diagram.induced (morphism d e f) 0).Weak :=
  Rows.Mor.Weak.of_edges ((Rows.algebra_iff _ _).mp (values_good d 0)).1
    ((Rows.algebra_iff _ _).mp (values_good e 0)).1
    (fun z x => (CategoryObject.map_iff d e f z x).mpr (h z x))

theorem reflects (d : CategoryObject P X) (e : CategoryObject P Y)
    {f : Transform X Y} (h : FullyFaithful f) (a b : Ob X) :
    Related d a b ↔ Related e (send f a) (send f b) :=
  Rows.Mor.Weak.related_iff (on_strings d e h) a b

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
