module
public import Geometry.SmallSpaceModel
public import Geometry.SimplicialPushoutProduct
public import WeakUnits.VerticalLifting

@[expose] public section

/-! # Lifting acyclic simplicial monos in the two presentations -/
namespace WeakUnits.Geometry.SingleSite
open CategoryTheory Limits Opposite HomotopicalAlgebra
open Sites (Shape Full)
noncomputable section
variable {K L A B : SSet.{0}}

open scoped Simplicial
open Pasting (KanFibration KanTest PartialMap)

theorem lifts {p : K ⟶ L} (h : KanFibration (extract p)) :
    Small.Anodyne.rlp p := by
  intro A B i w
  have m := Sites.PushoutProduct.mono_parameter i w.1
  have v : Theta.VerticalTest (extract i) := KanTest.vertical ((Small.weak_iff i).mp w.2) m
  constructor
  intro a b s
  obtain ⟨r,l,e⟩ := h.lift_monic m v (extract a) (extract b)
    (congrArg extract s.w)
  exact ⟨⟨Small.rebuild r,(Small.maps A K).symm.injective l,
    (Small.maps B L).symm.injective e⟩⟩

theorem terminal_maps {X : Pasting.Simp} {U : Pasting.Sub X}
    (a b : PartialMap U (fromSet (⊤_ SSet.{0}))) : a = b := by
  have e : a.asMap = b.asMap := (targetEquiv _ _).injective (Subsingleton.elim _ _)
  exact PartialMap.ext fun {n} x h => congrArg (fun f : Pasting.Map U.toSimp (fromSet (⊤_ SSet.{0})) => @f.app n ⟨x,h⟩) e

theorem to_terminal (h : SSet.KanComplex K) : KanFibration (extract (terminal.from K)) := by
  intro X U V i w a b _
  obtain ⟨r,l⟩ := Small.kan_iff.mp h i w a
  exact ⟨r,l,terminal_maps _ _⟩

local instance : ModelCategory SSet.{0} := model

theorem fibration (p : K ⟶ L) : Fibration p ↔ KanFibration (extract p) :=
  (right p).trans ⟨Small.kan_of_lifting p,lifts⟩

theorem fibrant (K : SSet.{0}) : IsFibrant K ↔ SSet.KanComplex K := by
  let := Sites.Recognition.model P
  exact ⟨fun h => Sites.Fibrant.values ((Sites.Recognition.fibrant P _).mp
    ((Transported.fibrant diagrams K).mp h)) star,
    fun h => (isFibrant_iff _).mpr ((fibration _).mpr (to_terminal h))⟩

end
end WeakUnits.Geometry.SingleSite
