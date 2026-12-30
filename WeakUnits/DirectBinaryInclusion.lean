module
public import WeakUnits.BinaryRestrictionTest

@[expose] public section

/-! # Testing all simplicial parameters on the concrete binary shape -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
noncomputable section
variable {n : Nat}

open Pasting (TrivialFibration)
namespace On

def passes (w : Wide (theta n)) (T : Pre (restricted n w)) :=
  ∀ z, TrivialFibration (restrictMap T (top (faces w z)))

theorem sections (i : Fin n) (z : Tree n) (e : z.val = pair n i) (x : Tree n) :
    ∀ f : (restricted n (positive n)).hom (some x) (some z),
      ¬ active n f.val ↔
        (faces (positive n) (some z)).has (x := some x) f ∨ lower n x.val := by
  rw [positive_eq]
  exact Direct.sections i z e x

theorem lemma_12_2 (i : Fin n) :
    ∃ z : Tree n, z.val = pair n i ∧
      ∀ T : Pre (restricted n (positive n)), InjectiveFibrant T → passes (positive n) T →
        TrivialFibration (restrictMap T (top (regionAt (positive n) (some z)))) := by
  rw [positive_eq]
  exact Direct.lemma_12_2 i

theorem dimension_four (i : Fin 4) (z : Tree 4) (e : z.val = pair 4 i)
    (Y : Pre (restricted 4 (positive 4))) (h : InjectiveFibrant Y) (s : passes (positive 4) Y) :
    (∀ x : Tree 4, ∀ f : (restricted 4 (positive 4)).hom (some x) (some z),
      ¬ active 4 f.val ↔
        (faces (positive 4) (some z)).has (x := some x) f ∨ lower 4 x.val) ∧
    TrivialFibration (restrictMap Y (top (regionAt (positive 4) (some z)))) :=
  Direct.dimension_four i z e Y h s

end On

end
end WeakUnits.Theta.Positive.PureSite.Direct
