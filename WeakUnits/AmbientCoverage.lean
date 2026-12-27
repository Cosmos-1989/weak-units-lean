module
public import WeakUnits.FreeDegrees
public import WeakUnits.DegreeZero

@[expose] public section

/-! # Every top section of a free tower lies in one of four explicit strata -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace FreeTower
variable (X : FreeTower)

open Dimension Ambient CutMaps

theorem cover₃ (z : X.Top) : ∃ x, X.ambient₃ x = z :=
  covered X.T (N := X.model.nerve₃) X.spaceIso.target z

theorem lower₃ (x : X.Arrow₃) (h : ¬ X.genuine₃ x) :
    ∃ y, X.ambient₂ y = X.ambient₃ x := by
  obtain ⟨b,rfl⟩ := Classical.byContradiction h
  let i := restrictIso X.H (N := X.model.nerve₂.pull (Reduction.top 2).r) X.planeIso.target
  obtain ⟨y,rfl⟩ := covered (lower X.H) (N := X.model.nerve₂) i b
  exact ⟨y,(Ambient.natural X.H X.k _).symm⟩

theorem lower₂ (x : X.Arrow₂) (h : ¬ X.genuine₂ x) :
    ∃ y, X.ambient₁ y = X.ambient₂ x := by
  obtain ⟨b,rfl⟩ := Classical.byContradiction h
  let N := X.model.graph.nerve₁
  let U := N.pull (Reduction.top 1).r
  let i := restrictIso X.L (N := U.pull (Reduction.top 2).r) X.pathsIso.target
  let j := restrictIso (lower X.L) (N := U) i
  obtain ⟨y,rfl⟩ := covered (lower (lower X.L)) (N := N) j b
  refine ⟨y,congrArg X.k.app ?_⟩
  exact ((Ambient.natural X.L X.m _).symm.trans (congrArg (raise X.H)
    (Ambient.natural (lower X.L) (X.m.pull (inc 3)) _).symm))

theorem lower₁ (x : X.Arrow₁) (h : ¬ X.genuine₁ x) :
    ∃ o, X.ambient₀ o = X.ambient₁ x := by
  obtain ⟨o,rfl⟩ := Classical.byContradiction h
  refine ⟨o,(X.principal₁ _).symm.trans ?_ |>.symm⟩
  exact ActiveEmbedding.total_eq (m := X.l.seq (X.m.seq X.k)) (x := disk₁) o

def Strata (z : X.Top) : Prop :=
  (∃ o, X.ambient₀ o = z) ∨ (∃ x, X.genuine₁ x ∧ X.ambient₁ x = z) ∨
  (∃ x, X.genuine₂ x ∧ X.ambient₂ x = z) ∨ (∃ x, X.genuine₃ x ∧ X.ambient₃ x = z)

theorem coverage (z : X.Top) : X.Strata z := by
  obtain ⟨a,rfl⟩ := X.cover₃ z
  by_cases h : X.genuine₃ a
  · exact .inr (.inr (.inr ⟨a,h,rfl⟩))
  obtain ⟨b,s⟩ := X.lower₃ a h
  by_cases k : X.genuine₂ b
  · exact .inr (.inr (.inl ⟨b,k,s⟩))
  obtain ⟨c,t⟩ := X.lower₂ b k
  by_cases l : X.genuine₁ c
  · exact .inr (.inl ⟨c,l,t.trans s⟩)
  obtain ⟨o,w⟩ := X.lower₁ c l
  exact .inl ⟨o,w.trans (t.trans s)⟩

theorem rigid (z : X.Top) : Fibre.Rigid X.T z := by
  obtain ⟨x,rfl⟩ := X.cover₃ z
  exact X.ambient_rigid₃ x

end FreeTower

end
end WeakUnits.Rewriting
