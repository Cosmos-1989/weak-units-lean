module
public import WeakUnits.StringInverseSpace

@[expose] public section

/-! # Univalence as a single weak equivalence to the space of equivalence arrows -/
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

open Pasting (WeakMap KanTest Sub)
open Prolong.Full (axis identityAt side AxisComplete axis_transport axis_natural)
namespace Inverses
open Pasting.ComponentsOf (Closed Preserves cut image_zero saturated move_image)
open OverConstant.Outer (source source_identity)
open Strings (endpoints)

open Pasting.Degeneracy (inject)

theorem all_units (h : KanTest (unit X)) (x : (axis X 1).obj n) (a : (arrows X).has x) :
    (identityAt X).saturation.has x := by
  let y : (arrows X).toSimp.obj n := ⟨x,a⟩
  let z := (arrows X).toSimp.act (Arrow.pick 0) y
  obtain ⟨s,e⟩ := h.onto z
  have b : (axis X 1).cls ((identityAt X).app s) = (axis X 1).quotient.app x :=
    congrArg (arrows X).incl.components e
  exact ⟨(axis X 0).cls s,b⟩

def comparisonIso (h : ∀ {n} (x : (axis X 1).obj n),
    (arrows X).has x → (identityAt X).saturation.has x) :
    SimpIso (arrows X).toSimp (identityAt X).saturation.toSimp where
  to := ⟨fun t => ⟨t.val,h t.val t.property⟩,fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨t.val,unit_components t.val t.property⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem complete_arrows (h : AxisComplete X) (x : (axis X 1).obj n) (a : (arrows X).has x) :
    (identityAt X).saturation.has x := by
  obtain ⟨t,⟨l,r⟩,e⟩ := a
  exact saturated _ (((axis X 1).quotient_zero _).trans e) (h.contains t l r)

theorem unit_test (k : KanObject (axis X 0)) (l : KanObject (axis X 1)) :
    KanTest (unit X) ↔ AxisComplete X := by
  constructor
  · intro h
    let i := comparisonIso (all_units h)
    have w : KanTest (inject (identityAt X)) :=
      KanTest.comp h (KanTest.of_equiv (HEquiv.of_iso i))
    refine ⟨KanTest.detect w k (Pasting.ComponentsOf.kan (saturated _) l),?_⟩
    intro t p q
    exact all_units h _ ⟨t,⟨p,q⟩,((axis X 1).quotient_zero _).symm⟩
  · intro h
    let i := comparisonIso (complete_arrows h)
    apply KanTest.of_equiv
    exact h.test.comp (HEquiv.of_iso i.symm)

theorem source_criterion (p : Map (axis X 0) S) (h : KanTest p) :
    KanTest ((src X).thenMap p) ↔ KanTest (unit X) := by
  have e : KanTest ((unit X).thenMap ((src X).thenMap p)) := by
    change KanTest (((unit X).thenMap (src X)).thenMap p)
    rw [unit_src]
    exact h
  exact ⟨fun q => KanTest.cancel_right q e,fun q => KanTest.cancel_left q e⟩

end Inverses
end
end WeakUnits.Theta.Positive.Rect.Algebra
