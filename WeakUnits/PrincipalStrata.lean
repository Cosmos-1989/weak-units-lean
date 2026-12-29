module
public import WeakUnits.InternalPrincipalArrows

@[expose] public section

/-! # Intrinsic dimension, generators and the positive strata of the strict computad -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad
noncomputable section
variable (P : Internal.Computad)

theorem genuine_path (a : (cells 3 1).obj P.L) :
    P.partitions.genuine₁ (P.edge a) ↔ ¬ Old 1 P.l a :=
  not_congr ((old_name 1 P.l a).trans
    (StrictTower.Computad.old_iff (x := disk₁) P.tower.D P.l ((globular 3 1).name a))).symm

theorem genuine_plane (a : (cells 3 2).obj P.H) :
    P.partitions.genuine₂ (P.box a) ↔ ¬ Old 2 P.m a := not_congr (old_name 2 P.m a).symm

theorem genuine_volume (a : (cells 3 3).obj P.T) :
    P.partitions.genuine₃ (P.cube a) ↔ ¬ Old 3 P.k a := not_congr (old_name 3 P.k a).symm

theorem zero (r : P.Arrow) :
    (description 3).HasDimension r 0 ↔ ∃ i, P.object i = r := by
  rw [P.dimension]
  constructor
  · intro h
    rcases P.partitions.coverage (P.enter r) with ⟨o,e⟩ | ⟨x,u,e⟩ | ⟨x,u,e⟩ | ⟨x,u,e⟩
    · exact ⟨o,(P.enter_object o).trans e⟩
    · rw [← e,P.partitions.deg₁ x u] at h
      cases h
    · rw [← e,P.partitions.deg₂ x u] at h
      cases h
    · rw [← e,P.partitions.deg₃ x u] at h
      cases h
  rintro ⟨i,rfl⟩
  rw [P.enter_object]
  exact P.partitions.deg₀ i

theorem positive_nongenerator (r : P.Arrow) :
    ¬ P.partitions.basic (P.enter r) ↔
      ¬ (description 3).HasDimension r 0 ∧ ¬ P.Generator r := by
  rw [P.basic,P.zero]
  exact not_or

theorem path_dimension (a : (cells 3 1).obj P.L) (h : ¬ Old 1 P.l a) :
    (description 3).HasDimension (P.path a) 1 := by
  rw [P.dimension,P.enter_path]
  exact P.partitions.deg₁ _ ((P.genuine_path a).mpr h)

theorem plane_dimension (a : (cells 3 2).obj P.H) (h : ¬ Old 2 P.m a) :
    (description 3).HasDimension (P.planeArrow a) 2 := by
  rw [P.dimension,P.enter_plane]
  exact P.partitions.deg₂ _ ((P.genuine_plane a).mpr h)

theorem volume_dimension (a : (cells 3 3).obj P.T) (h : ¬ Old 3 P.k a) :
    (description 3).HasDimension (P.volume a) 3 := by
  rw [P.dimension,P.enter_volume]
  exact P.partitions.deg₃ _ ((P.genuine_volume a).mpr h)

theorem stratification (r : P.Arrow) :
    (∃ i, P.object i = r) ∨ (∃ a, ¬ Old 1 P.l a ∧ P.path a = r) ∨
      (∃ a, ¬ Old 2 P.m a ∧ P.planeArrow a = r) ∨ (∃ a, ¬ Old 3 P.k a ∧ P.volume a = r) := by
  rcases P.partitions.coverage (P.enter r) with ⟨o,e⟩ | ⟨x,u,e⟩ | ⟨x,u,e⟩ | ⟨x,u,e⟩
  · exact .inl ⟨o,(P.enter_object o).trans e⟩
  · let a := (globular 3 1).read (X := P.L) x
    have t : P.edge a = x := (globular 3 1).name_read _
    exact .inr (.inl ⟨a,(P.genuine_path a).mp (t.symm ▸ u),
      (P.enter_path a).trans ((congrArg P.partitions.ambient₁ t).trans e)⟩)
  · let a := (globular 3 2).read (X := P.H) x
    have t : P.box a = x := (globular 3 2).name_read _
    exact .inr (.inr (.inl ⟨a,(P.genuine_plane a).mp (t.symm ▸ u),
      (P.enter_plane a).trans ((congrArg P.partitions.ambient₂ t).trans e)⟩))
  · let a := (globular 3 3).read (X := P.T) x
    have t : P.cube a = x := (globular 3 3).name_read _
    exact .inr (.inr (.inr ⟨a,(P.genuine_volume a).mp (t.symm ▸ u),
      (P.enter_volume a).trans ((congrArg P.partitions.ambient₃ t).trans e)⟩))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
