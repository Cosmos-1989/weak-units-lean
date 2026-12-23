module
public import WeakUnits.MatchingFibres

@[expose] public section

/-! # The lower stages are unchanged in the middle presheaf -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Matching
open Pasting.Arc (atEnd Joins Covers Separates)
variable {a b c : (siteCat n).Obj}

variable {D E F : Data n}

def lowerPair (D : Data n) : NatMap D.R (middle D) where
  app r :=
    { rim := ((bound n).unitAt D.R).app r
      cells := fun j => (D.leg j).app r
      faces := fun j => Label.ext fun f _ => ((D.leg j).natural f r).symm
      link := ⟨D.path.app r,D.ends r 0,D.ends r 1,
        Label.ext fun f _ => (D.path.natural f r).symm⟩ }
  natural f r := Pair.ext (((bound n).unitAt D.R).natural f r) fun j => (D.leg j).natural f r

theorem lower_projection (D : Data n) (j) :
    (lowerPair D).seq (projection D j) = D.leg j := rfl

theorem lower_bijective (D : Data n) (h : low n c) :
    Function.Injective (@(lowerPair D).app c) ∧ Function.Surjective (@(lowerPair D).app c) := by
  have k := (bound n).unit_bijective D.R (x := c) h
  refine ⟨fun _ _ e => k.1 (congrArg Pair.rim e),?_⟩
  intro t
  obtain ⟨r,e⟩ := k.2 t.rim
  refine ⟨r,Pair.ext e ?_⟩
  intro j
  apply ((bound n).unit_bijective (D.A j) (x := c) h).1
  exact ((Pair.faces (D := D) ((lowerPair D).app r) j).trans
    (congrArg (fun p : Rim D c => p.post (D.leg j)) e)).trans (t.faces j).symm

/-- The projection test at the highest globe uses its full boundary. -/
theorem comparison (k : Good D) (l : ∀ r : Rim D (peak n), Classifies r) :
    StrictSegal (system n) (middle D) ∧
    (∀ j, (lowerPair D).seq (projection D j) = D.leg j) ∧
    (∀ c, low n c → Function.Injective (@(lowerPair D).app c) ∧
      Function.Surjective (@(lowerPair D).app c)) ∧
    ∀ (r : Rim D (peak n)) (j : Fin 2), Function.Injective (project r j) ∧
      Function.Surjective (project r j) :=
  ⟨strict k,lower_projection D,fun _ => lower_bijective D,
    fun r j => fibres k.segal.injective r (l r) j⟩

end Matching

end
end WeakUnits.Theta.Positive.PureSite
