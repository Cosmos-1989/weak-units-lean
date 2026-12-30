module
public import WeakUnits.PrincipalStrata

@[expose] public section

/-! # The actual stratum and nongenerator condition for a strict principal arrow -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
noncomputable section
variable (P : Internal.Computad)

theorem stratify_composite (r : P.Arrow) (pos : ¬ (description 3).HasDimension r 0)
    (ng : ¬ P.Generator r) :
    (∃ a, P.partitions.composite₁ (P.edge a) ∧ P.path a = r) ∨
    (∃ a, P.partitions.composite₂ (P.box a) ∧ P.planeArrow a = r) ∨
    (∃ a, P.partitions.composite₃ (P.cube a) ∧ P.volume a = r) := by
  rcases P.stratification r with u | ⟨a,f,rfl⟩ | ⟨a,f,rfl⟩ | ⟨a,f,rfl⟩
  · exact (pos ((P.zero r).mpr u)).elim
  · refine .inl ⟨a,⟨(P.genuine_path a).mpr f,?_⟩,rfl⟩
    intro i e
    exact ng (.inl ⟨i,(P.enter_path (P.t i)).trans
      ((congrArg P.partitions.ambient₁ e).trans (P.enter_path a).symm)⟩)
  · refine .inr (.inl ⟨a,⟨(P.genuine_plane a).mpr f,?_⟩,rfl⟩)
    intro i e
    exact ng (.inr (.inl ⟨i,(P.enter_plane (P.s i)).trans
      ((congrArg P.partitions.ambient₂ e).trans (P.enter_plane a).symm)⟩))
  refine .inr (.inr ⟨a,⟨(P.genuine_volume a).mpr f,?_⟩,rfl⟩)
  intro i e
  exact ng (.inr (.inr ⟨i,(P.enter_volume (P.u i)).trans
    ((congrArg P.partitions.ambient₃ e).trans (P.enter_volume a).symm)⟩))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
