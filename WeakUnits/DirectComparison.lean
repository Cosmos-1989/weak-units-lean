module
public import WeakUnits.DirectModels
public import WeakUnits.TupleModel
public import WeakUnits.DiagramInverses
public import WeakUnits.TamNerveEquivalence

@[expose] public section

/-! # The functors and all four natural transformations of Proposition 15.1 -/

namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun Change)
open Recursive.Essential (tupleSets tupleSets_eq)
open Theta.Positive.Rect.Direct (models models_eq)
noncomputable section

open Ordinary (Leg restrict)
open Coordinates (discretize)
open Coordinates.Completion (realize again viaMiddle discreteLeg ηLeg includeLeg projectLeg)

def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f

def changeOfLeg {C : Relative.{1,0}} {F G : RelFun C C}
    (l : Leg (restrict F (fun _ => True)) (restrict G (fun _ => True))) : Change F G :=
  ⟨l.atObj,l.we,fun f => l.square ⟨_,_,f⟩ trivial⟩

/-- Completion and discretization detect weak equivalences. Their
comparisons have the shapes id → GF and id → L ← H → FG. -/
theorem proposition_diagrams (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧
      Nonempty (Change (.identity _) (F.follow G)) ∧
      ∃ L H : RelFun (models n) (models n),
        Nonempty (Change (.identity _) L) ∧ Nonempty (Change H L) ∧
        Nonempty (Change H (G.follow F)) := by
  rw [tupleSets_eq,models_eq]
  exact ⟨realize n,discretize n,fun f => Coordinates.Completion.criterion f,
    fun f => Coordinates.reflects f,⟨changeOfLeg (discreteLeg n _)⟩,
    again n,viaMiddle n,⟨changeOfLeg (ηLeg n _)⟩,⟨changeOfLeg (includeLeg n _)⟩,
    ⟨changeOfLeg (projectLeg n _)⟩⟩

end
end WeakUnits.Tamsamani
