module
public import WeakUnits.StrictProjectedLabels

@[expose] public section

/-! # The common collapse for the strict computad and every four-dimensional test -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse Theta.Dimension
noncomputable section
variable (P : Internal.Computad) {x : (theta 4).Obj}
local notation "R" => Reduction.top 3
local notation "D" => description 3

abbrev asFunctor {x : (theta 4).Obj} (a : P.partitions.T.obj x) :
    (strict 3).Hom ((D).shape ((R).r.obj x)) P.T := a
/-- The strict reduction of the truncated test supplies the ambient
initial object. Every intermediate first leg, without a split or
activity assumption, has the same reduced projection. -/
theorem lemma_5_2 (a : P.partitions.T.obj x) :
    ∃ r : (D).ReductionOf (P.asFunctor a),
      let p : Decomposition P.partitions.T a := r.ambient (x := x)
      (∀ s : (D).ReductionOf (P.asFunctor a), s = r) ∧
      p.map = (theta 4).mul ((R).projection x) ((R).i.map ((D).decode r.collapse)) ∧
      Split p.map ∧ OnGenerators P.partitions.T p.label ∧
      OnArrows P.partitions.T p.label ∧
      total (X := P.partitions.T) p.label = P.enter ((strict 3).mul ((D).principal r.shape) r.label) ∧
      p.Initial ∧ (∀ q : Decomposition P.partitions.T a, Split q.map → q = p) ∧
      ∀ (q : Decomposition P.partitions.T a)
        (t : Decomposition (yo q.shape) (x := x) q.map), Split t.map →
        p.shape = t.shape ∧ HEq p.map t.map ∧
        HEq p.label (P.partitions.T.res t.label q.label) := by
  obtain ⟨r⟩ := (D).hasReduction P.effective (P.asFunctor a)
  let p : Decomposition P.partitions.T a := r.ambient (x := x)
  have h : Effective P.partitions.T := P.partitions.effective₃_four
  have u : Split p.map := r.ambient_split
  have g : OnGenerators P.partitions.T p.label := (h.check _).mpr p.nd
  refine ⟨r,fun s => s.uniq r,r.formula,u,g,(h.composites _).mp g,?_,
    r.ambient_initial P.effective,fun q k => Decomposition.rigid k u,fun q t k => Decomposition.through h u q t k⟩
  calc
    total (X := P.partitions.T) p.label = total (X := P.partitions.T) a := by
      exact (total_active p.label (active_of_split _ u)).symm.trans
        (congrArg (total (X := P.partitions.T) (x := x)) p.comp)
    _ = _ := (P.total_enter x a).trans (congrArg P.enter r.principal.symm)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
