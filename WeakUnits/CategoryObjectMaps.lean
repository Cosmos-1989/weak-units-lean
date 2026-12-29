module
public import WeakUnits.AlgebraTupleValues

@[expose] public section

/-! # Testing equivalences of category objects on the actual prescribed hom presheaves -/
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

variable {P : Inner C}

namespace CategoryObject
variable (d : CategoryObject P X) (e : CategoryObject P Y) (f : Transform X Y)

def morphism (d : CategoryObject P X) (e : CategoryObject P Y) (f : Transform X Y) :
    (values d).Hom (values e) :=
  (algebraOf P).map (a := ⟨X,d⟩) (b := ⟨Y,e⟩) f

theorem tuple_equiv (z : Tuple.Points X n) (x : C.Obj) :
    HEquiv ((atTuple d z).val x) :=
  (Bundle.evaluate_weak (Split.family d.fibrant) z x).comp
    (HEquiv.of_iso (Split.identify d.fibrant z x))

theorem map_iff (z : Tuple.Points X n) (x : C.Obj) :
    HEquiv ((morphism d e f).val.val (Diagram.cell (values d) z x)) ↔
      HEquiv ((Tuple.induced f z).val x) := by
  have a := tuple_equiv d z x
  have b := tuple_equiv e (Tuple.send f z) x
  exact ⟨fun w => HEquiv.cancel_left a (w.comp b),fun w => HEquiv.cancel_right b (a.comp w)⟩

theorem values_good (d : CategoryObject P X) : IsAlgebra P (values d) :=
  ((algebraOf P).obj ⟨X,d⟩).property

include d e in
theorem weak_iff :
    Theory.Pointwise f ↔ HEquiv (f.val (0,C.pt)) ∧
      ∀ (z : Tuple.Points X 1) x, HEquiv ((Tuple.induced f z).val x) :=
  ((comparison_of_categories P).detects (X := ⟨X,d⟩) (Y := ⟨Y,e⟩) f).symm.trans
    ((algebra_edge_test (values_good d) (values_good e) (morphism d e f)).trans
      (and_congr_right fun _ => forall_congr' fun z => forall_congr' fun x => map_iff d e f z x))

end CategoryObject

end
end WeakUnits.Theta.Positive.Rect.Algebra
