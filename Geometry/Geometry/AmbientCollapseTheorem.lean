module
public import Geometry.ReducedTestIsomorphism

@[expose] public section

/-! # Strict and ambient initial factorizations for the computad -/
namespace WeakUnits.Geometry.Subdivision.ReducedTests
open CategoryTheory
open Theta Theta.Site Theta.Collapse Theta.Dimension StrictTower
noncomputable section
variable (P : Globes.Internal.Computad) {x : (theta 4).Obj} (a : P.partitions.T.obj x)
local notation "D" => description 3
local notation "R" => Reduction.top 3
abbrev Source := StrictReductions.Factor (description 3) (P.asFunctor a)

abbrev Target := Decomposition P.partitions.T a

/-- Both functors are strict inverses, including on noninitial presentations. -/
def comparison : IsoCat (Source P a) (Target P a) :=
  fullComparison (description 3) x (P.asFunctor a) P.effective

theorem preserves (p : Source P a) :
    Split ((comparison P a).functor.obj p).map ↔ (D).Shrinks p.map := by
  refine (Projected.split (x := x) ((D).decode p.map)).trans ?_
  rw [← (D).shrink_iff,(D).on_decode]

theorem canonical (r : (D).ReductionOf (P.asFunctor a)) :
    (comparison P a).functor.obj (StrictReductions.canonical r) = r.ambient (x := x) := rfl

theorem lemma_5_2 :
    ∃! r : (D).ReductionOf (P.asFunctor a),
      let q := (comparison P a).functor.obj (StrictReductions.canonical r)
      Nonempty (Limits.IsInitial (StrictReductions.canonical r)) ∧
      Nonempty (Limits.IsInitial q) ∧
      q.map = (theta 4).mul ((R).projection x) ((R).i.map ((D).decode r.collapse)) ∧
      (∀ t : Target P a, Nonempty (Limits.IsInitial t) ↔ t = q) ∧
      ∀ (p : Target P a) (t : Decomposition (yo p.shape) (x := x) p.map),
        Split t.map → q.shape = t.shape ∧ HEq q.map t.map ∧
          HEq q.label (P.partitions.T.res t.label p.label) := by
  obtain ⟨r,e⟩ := P.lemma_5_2 a
  obtain ⟨u,h,_,_,_,_,v,w,j⟩ := e
  refine ⟨r,⟨⟨StrictReductions.initial P.effective r⟩,⟨initial v⟩,h,?_,j⟩,fun s _ => u s⟩
  intro t
  exact ⟨fun b => w t ((initial_iff P.partitions.effective₃_four t).mp b),fun l =>
    l.symm ▸ (show Nonempty (Limits.IsInitial ((comparison P a).functor.obj
      (StrictReductions.canonical r))) from ⟨initial v⟩)⟩

end
end WeakUnits.Geometry.Subdivision.ReducedTests
