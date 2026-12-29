module
public import WeakUnits.CategoricalAlgebraLocalization

@[expose] public section

/-! # The comparison acts on prescribed homs, their maps and all consecutive edges -/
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
variable (d : CategoryObject P X)

def values (d : CategoryObject P X) : Diagram C :=
  ((algebraOf P).obj ⟨X,d⟩).val

def atTuple (d : CategoryObject P X) (z : Tuple.Points X n) :
    Transform (Diagram.value (values d) z) (Tuple.fibre X z) :=
  ((Bundle.evaluate (Split.family d.fibrant)).val z).thenMap (Split.out d.fibrant z)

def inverse (d : CategoryObject P X) (z : Tuple.Points X n) :
    Transform (Tuple.fibre X z) (Diagram.value (values d) z) :=
  (Split.back d.fibrant z).thenMap ((Bundle.insert (Split.family d.fibrant)).val z)

theorem at_inverse (z : Tuple.Points X n) :
    (atTuple d z).thenMap (inverse d z) = Transform.id _ := by
  let u := Split.family d.fibrant
  exact (congrArg (fun f => (((Bundle.evaluate u).val z).thenMap f).thenMap
    ((Bundle.insert u).val z)) (Split.out_back d.fibrant z)).trans
    (Bundle.evaluate_insert u z)

theorem inverse_at (z : Tuple.Points X n) :
    (inverse d z).thenMap (atTuple d z) = Transform.id _ :=
  (congrArg (fun f => ((Split.back d.fibrant z).thenMap f).thenMap (Split.out d.fibrant z))
    (Bundle.insert_evaluate (Split.family d.fibrant) z)).trans (Split.back_out d.fibrant z)

theorem at_natural (e : CategoryObject P Y) (f : Transform X Y) (z : Tuple.Points X n) :
    (atTuple d z).thenMap (Tuple.induced f z) =
      ((Diagram.induced ((algebraOf P).map (a := ⟨X,d⟩) (b := ⟨Y,e⟩) f) 0).val z).thenMap
        (atTuple e (Tuple.send f z)) := rfl

def onEdges (d : CategoryObject P X) (z : Tuple.Points X n) :
    Transform ((Diagram.rows (values d) 0).links z) (Tuple.links X z) :=
  ((Bundle.evaluate (Split.family d.fibrant)).edges z).thenMap (Split.edgeMap d.fibrant z)

theorem spine_at (z : Tuple.Points X n) :
    ((Diagram.rows (values d) 0).spine z).thenMap (onEdges d z) =
      (atTuple d z).thenMap (Tuple.segal X z) := rfl

end CategoryObject

end
end WeakUnits.Theta.Positive.Rect.Algebra
