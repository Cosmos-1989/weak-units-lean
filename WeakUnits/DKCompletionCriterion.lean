module
public import WeakUnits.CompletionOnObjects

@[expose] public section

/-! # A map of category objects is Dwyer–Kan exactly when its completion is levelwise equivalent -/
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


theorem post_faithful {g : Transform V W} (h : FullyFaithful g) (f : Transform U V) :
    FullyFaithful (f.thenMap g) ↔ FullyFaithful f :=
  ⟨fun k z x => HEquiv.cancel_right (h (Tuple.send f z) x) (k z x),
    fun k z x => (k z x).comp (h (Tuple.send f z) x)⟩

theorem pre_faithful {f : Transform U V} (d : FullyFaithful f) (o : Onto f)
    (k : InjectiveFibrant V) (l : InjectiveFibrant W) (g : Transform V W) :
    FullyFaithful (f.thenMap g) ↔ FullyFaithful g := by
  refine ⟨fun h z t => ?_,fun h => (post_faithful h f).mpr d⟩
  let b : Tuple.Points U 1 := fun i => (o (z i)).choose
  have p : ∀ i, (axis V 0).cls (Tuple.send f b i) = (axis V 0).cls (z i) :=
    fun i => (o _).choose_spec
  exact (Tamsamani.Coordinates.induced_iff g k l (a := Tuple.send f b) (b := z) p t).mp
    (HEquiv.cancel_left (d b t) (h b t))

theorem faithful_iff (d : Input U) (e : Input V) (f : Transform U V) :
    FullyFaithful f ↔ FullyFaithful (map f) := by
  have u := inner d
  have v := inner e
  refine (post_faithful (g := η V) (unit_homs v) f).symm.trans ?_
  rw [← Multi.OuterStep.natural]
  exact pre_faithful (unit_homs u) (unit_onto u) (fold u).injective (fold v).injective _

theorem completion_iff (d : Input U) (e : Input V) (f : Transform U V) :
    Test e f ↔ Theory.Pointwise (map f) := by
  change Essential e f ∧ FullyFaithful f ↔ _
  rw [essential_iff d e f,faithful_iff d e f]
  have a := fold (inner d)
  have b := fold (inner e)
  exact ⟨fun h => Multi.recognize _ a b h.1 h.2,fun h =>
    ⟨fun y => (h _).onto y,Tuple.induced_equiv _ a.injective b.injective h⟩⟩

theorem complete_iff (d : Input U) (e : Input V) (k : AxisComplete U) (l : AxisComplete V)
    (f : Transform U V) : Test e f ↔ Theory.Pointwise f := by
  change Essential e f ∧ FullyFaithful f ↔ _
  rw [cover_iff e l f]
  have a := (hom_objects n _).mpr ⟨d,k⟩
  have b := (hom_objects n _).mpr ⟨e,l⟩
  exact ⟨fun h => Multi.recognize _ a b h.1 h.2,fun h =>
    ⟨fun y => (h _).onto y,Tuple.induced_equiv _ a.injective b.injective h⟩⟩

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
