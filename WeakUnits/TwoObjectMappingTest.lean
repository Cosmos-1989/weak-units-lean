module
public import WeakUnits.DerivedFamilyMaps
public import WeakUnits.ZeroComponents

@[expose] public section

/-! # Two completed mapping spaces suffice to detect Dwyer–Kan equivalences -/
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

open Cells.Native.Globular.Ground (bijective)

theorem left_test {X Y : Pre C} (f : Transform X Y)
    (a : Function.Surjective (f.into X).components)
    (b : Function.Injective (f.into Y).components) : Theory.Pointwise f := by
  obtain ⟨z,h⟩ := a ((X.maps X).cls (Transform.id X).plain)
  obtain ⟨s,rfl⟩ := Quotient.exists_rep z
  have e : (X.maps X).cls ((f.into X).app s) = (X.maps X).cls (Transform.id X).plain := h
  rw [← Transform.plain_forget s] at e
  let g := Transform.forget s
  have l : (X.maps X).cls (f.thenMap g).plain = (X.maps X).cls (Transform.id X).plain := e
  have r : (Y.maps Y).cls (g.thenMap f).plain = (Y.maps Y).cls (Transform.id Y).plain :=
    b (congrArg (f.out X).components l)
  exact fun x => ⟨g.val x,Row.at_entry l x,Row.at_entry r x⟩

theorem right_test {X Y : Pre C} (f : Transform X Y)
    (a : Function.Surjective (f.out Y).components)
    (b : Function.Injective (f.out X).components) : Theory.Pointwise f := by
  obtain ⟨z,h⟩ := a ((Y.maps Y).cls (Transform.id Y).plain)
  obtain ⟨s,rfl⟩ := Quotient.exists_rep z
  have e : (Y.maps Y).cls ((f.out Y).app s) = (Y.maps Y).cls (Transform.id Y).plain := h
  rw [← Transform.plain_forget s] at e
  let g := Transform.forget s
  have r : (Y.maps Y).cls (g.thenMap f).plain = (Y.maps Y).cls (Transform.id Y).plain := e
  have l : (X.maps X).cls (f.thenMap g).plain = (X.maps X).cls (Transform.id X).plain :=
    b (congrArg (f.into Y).components r)
  exact fun x => ⟨g.val x,Row.at_entry l x,Row.at_entry r x⟩

theorem pre_test (d : Input U) (e : Input V) (f : Transform U V) :
    Test e f ↔ Function.Surjective (pre f U).components ∧
      Function.Injective (pre f V).components :=
  ⟨fun h => ⟨(bijective (pre_equiv d e d h)).2,(bijective (pre_equiv d e e h)).1⟩,
    fun h => (completion_iff d e f).mpr (left_test (map f) h.1 h.2)⟩

theorem post_test (d : Input U) (e : Input V) (f : Transform U V) :
    Test e f ↔ Function.Surjective (post f V).components ∧
      Function.Injective (post f U).components :=
  ⟨fun h => ⟨(bijective (post_equiv V d e h)).2,(bijective (post_equiv U d e h)).1⟩,
    fun h => (completion_iff d e f).mpr (right_test (map f) h.1 h.2)⟩

end Derived
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
