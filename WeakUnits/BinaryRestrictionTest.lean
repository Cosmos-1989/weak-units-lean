module
public import WeakUnits.PureBinarySections

@[expose] public section

/-! # The binary Segal lifting test directly on the pure positive site -/
namespace WeakUnits.Theta.Positive.PureSite.Direct
open Site Rect
noncomputable section
variable {n : Nat}

open Pasting (TrivialFibration)
variable {T : Pre (shapes n)}

def passes (T : Pre (shapes n)) :=
  ∀ z, TrivialFibration (restrictMap T (top (faces (n := n) z)))

theorem fibrant (u : InjectiveFibrant T) (s : passes T) : SegalFibrant (system n) T := by
  refine ⟨u,fun z => ?_⟩
  erw [← faces_eq (n := n) z]
  exact s z

theorem restriction (u : InjectiveFibrant T) (s : passes T) (z : (shapes n).Obj) :
    TrivialFibration (restrictMap T (top (regionAt (n := n) z))) := by
  rw [region_eq]
  exact enlarged (fibrant u s) z

theorem lemma_12_2 (i : Fin n) :
    ∃ z : Tree n, z.val = pair n i ∧
      ∀ T : Pre (shapes n), InjectiveFibrant T → passes T →
        TrivialFibration (restrictMap T (top (regionAt (n := n) (some z)))) :=
  ⟨⟨_,pair_pure n i⟩,rfl,fun _ u s => restriction u s _⟩

theorem dimension_four (i : Fin 4) (z : Tree 4) (e : z.val = pair 4 i)
    (Y : Pre (shapes 4)) (h : InjectiveFibrant Y) (s : passes Y) :
    (∀ x : Tree 4, ∀ f : (shapes 4).hom (some x) (some z),
      ¬ active 4 f.val ↔ (faces (n := 4) (some z)).has (x := some x) f ∨ lower 4 x.val) ∧
    TrivialFibration (restrictMap Y (top (regionAt (n := 4) (some z)))) :=
  ⟨sections i z e,restriction h s _⟩

end
end WeakUnits.Theta.Positive.PureSite.Direct
