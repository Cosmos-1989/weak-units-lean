module
public import WeakUnits.ConsecutiveChains
public import WeakUnits.EnrichedFixedArrows

@[expose] public section

/-! # Nerves of small full simplicial subcategories -/

namespace WeakUnits.Rezk.Kan.Enriched.Full
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open MG (Chain Labelled)
open Pasting (Simp Map SimpIso KanObject KanFibration TrivialFibration HEquiv)
open Classical
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {I : Type} {U : I → (diagrams M).Obj}

abbrev Diagram (U : I → (diagrams M).Obj) (m k : Nat) := Labelled (atDegree M k) U m

def nerve (U : I → (diagrams M).Obj) : Space.{0} 1 where
  pt p k := Diagram U p.1 k
  res i s x := {
    point j := x.point (i.1.app j)
    arrow h := (operator M s).map (x.arrow (i.1.mono _ _ h))
    unit j := (congrArg (operator M s).map (x.unit (i.1.app j))).trans ((operator M s).one _)
    law h l := ((operator M s).mul _ _).symm.trans
      (congrArg (operator M s).map (x.law (i.1.mono _ _ h) (i.1.mono _ _ l))) }
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def embed (U : I → (diagrams M).Obj) : Hom (nerve U) (strings M) :=
  ⟨fun t => t.forget,fun _ _ _ => rfl⟩

theorem mono (d : Function.Injective U) : Mono (embed U) :=
  fun _ _ => Labelled.injective d

theorem covered {p : Shape 1} (x : (strings M).pt p k)
    (h : ∀ i, ∃ t, U t = x.point i) : (range (embed U)).has x :=
  (Labelled.exists_iff x).mpr h

end
end WeakUnits.Rezk.Kan.Enriched.Full
