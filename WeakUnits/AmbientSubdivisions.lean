module
public import WeakUnits.AmbientCoverage
public import WeakUnits.FreeBases
public import WeakUnits.PrincipalGlobe

@[expose] public section

/-! # The proper subdivision theorem for every arrow of the common free nerve -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Dimension Ambient CutMaps

open Join

/-- These are the zero-cells and the three specified families of generators,
each read as a principal arrow of the same nerve. -/
def basic (z : X.Top) : Prop :=
  (∃ o, X.ambient₀ o = z) ∨ (∃ i, X.ambient₁ (X.t i) = z) ∨
  (∃ i, X.ambient₂ (X.s i) = z) ∨ (∃ i, X.ambient₃ (X.u i) = z)

theorem all_finite (z : X.Top) : FiniteOrder (Fibre.all X.T z) := by
  obtain ⟨x,rfl⟩ := X.cover₃ z
  exact (X.change₃ x).all.symm.finite (X.finite₃ x)

theorem no_cuts (z : X.Top) (h : X.basic z) (p : Fibre X.T z) : ¬ p.Proper := by
  rcases h with ⟨o,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact of_vertex X.effective₃_four (X.deg₀ o) p
  · obtain ⟨a,rfl⟩ := (X.change₁ (X.t i)).all.onto p
    exact fun w => X.indivisible₁ i a (((X.change₁ (X.t i)).restrict a).mpr w)
  · obtain ⟨a,rfl⟩ := (X.change₂ (X.s i)).all.onto p
    exact fun w => X.indivisible₂ i a (((X.change₂ (X.s i)).restrict a).mpr w)
  obtain ⟨a,rfl⟩ := (X.change₃ (X.u i)).all.onto p
  exact fun w => X.indivisible₃ i a (((X.change₃ (X.u i)).restrict a).mpr w)

theorem proper_conical (z : X.Top) (h : ¬ X.basic z) : Conical (Fibre.proper X.T z) := by
  rcases X.coverage z with ⟨o,rfl⟩ | ⟨x,u,rfl⟩ | ⟨x,u,rfl⟩ | ⟨x,u,rfl⟩
  · exact False.elim (h (.inl ⟨o,rfl⟩))
  · exact (X.change₁ x).proper.symm.conical (X.conical₁ x
      ⟨u,fun i e => h (.inr (.inl ⟨i,congrArg X.ambient₁ e⟩))⟩)
  · exact (X.change₂ x).proper.symm.conical (X.conical₂ x
      ⟨u,fun i e => h (.inr (.inr (.inl ⟨i,congrArg X.ambient₂ e⟩)))⟩)
  exact (X.change₃ x).proper.symm.conical (X.conical₃ x
    ⟨u,fun i e => h (.inr (.inr (.inr ⟨i,congrArg X.ambient₃ e⟩)))⟩)

theorem admits_cut (z : X.Top) : Nonempty (Fibre.proper X.T z).Obj ↔ ¬ X.basic z :=
  ⟨fun ⟨p⟩ h => X.no_cuts z h p.val p.property,
    fun h => Covering.inhabited (X.proper_conical z h)⟩

theorem proposition_4_3 (z : X.Top) (h : ¬ X.basic z) :
    Pasting.Fillers.Acyclic (Join.Nerves.typeOf (Fibre.proper X.T z)) :=
  Join.Nerves.conical (X.proper_conical z h)

end FreeTower

end
end WeakUnits.Rewriting
