module
public import WeakUnits.PathIntervals

@[expose] public section

/-! # Typed path labels, with the ordinary nerve grading -/
namespace WeakUnits.Rewriting.Incidence
open Theta Site Collapse Interval CutMaps
variable {E : Type} (G : Incidence E)

noncomputable abbrev nerve₁ := Interval.ordinary G.paths
abbrev Globe₁ := Chain G.paths 1

theorem read {X : OrdinalShape} (p : Chain G.paths X.len) :
    Chain.total (A := G.paths) (n := 1) (Theta.total (X := G.nerve₁) (x := X) p) = p.total :=
  p.res_active ((topGlobe 1).active X).1

theorem criterion {X : OrdinalShape} (p : Chain G.paths X.len) (r : Globe₁ G) :
    Theta.total (X := G.nerve₁) (x := X) p = r ↔ p.total = r.total :=
  ⟨fun e => (G.read (X := X) p).symm.trans (congrArg Chain.total e),
    fun e => Chain.single_ext ((G.read (X := X) p).trans e)⟩

noncomputable def grade₁ : Grade G.nerve₁ where
  wt s := G.length.top.score (Chain.total (A := G.paths) s)
  leading := Weight.top
  mono := by
    intro x y p q h
    simp only [Weight.lt] at h
    omega
  same f s u := congrArg G.length.top.score (Chain.res_active s u.1)
  inert := by
    intro x y f s h u v
    have g := G.length.top.subinterval ((ordinary_iff (X := y) (A := G.paths)).mp h)
      (Hom.outer f)
    exact g.resolve_right (fun r => (Support.thetaSystem 1).not_active u v
      ((OrdinalShape.active_iff _).mpr r.2))

theorem located₁ : G.grade₁.Located := by
  intro x s h
  exact ⟨⟨0,Nat.pos_of_ne_zero (fun t => h (G.length.empty s t))⟩,trivial⟩

theorem preserve₁ {X} {p : G.nerve₁.obj X}
    (h : Nondegenerate (Support.thetaSystem 1) G.nerve₁ p) :
    Preserves (X := G.nerve₁) (Support.thetaSystem 1) p := by
  intro Y f u
  change OrdinalShape at X Y
  change Hom Y X at f
  apply (ordinary_iff (X := Y) (A := G.paths)).mpr
  intro i
  have v := (ordinary_iff (X := X) (A := G.paths)).mp h
  let c : Unit → Hom Y X := fun _ => f
  obtain ⟨⟨_,j,e⟩⟩ := Wreath.hit (thetaClosed 0) (Y := fun _ => X) (p := c)
    (single (thetaClosed 1) u) i
  exact G.length.pos (Nat.lt_of_lt_of_le (G.length.ne (v j)) (G.length.cross _ e))

noncomputable def letter₁ (i : E) : G.Globe₁ := Chain.single G.paths (Arrow.edge G i)

theorem letter₁_val (i : E) : (G.letter₁ i).total = Arrow.edge G i :=
  Chain.single_total _ _

noncomputable def edges :
    Generators (Support.thetaSystem 1) G.grade₁.lower E (topGlobe 1).obj :=
  G.grade₁.generators G.located₁ G.letter₁
    (by
      intro i j e
      have u := (G.letter₁_val i).symm.trans ((congrArg Chain.total e).trans (G.letter₁_val j))
      exact (List.cons.inj (congrArg Arrow.word u)).1)
    (fun i h => by
      change G.length.rank (G.letter₁ i).total = 0 at h
      rw [G.letter₁_val] at h
      exact Nat.one_ne_zero h)

noncomputable def unaryWeights : Weights G.edges.generated := by
  apply G.grade₁.generatorWeights
  intro X s _ h i e
  have t := (G.read (X := X) s).symm.trans
    ((congrArg (Chain.total (A := G.paths) (n := 1)) e).trans
      ((G.read (X := (topGlobe 1).obj) (G.letter₁ i)).trans (G.letter₁_val _)))
  let q : Column G.paths (Arrow.edge G i) :=
    ⟨Shape.len X,s,t,(ordinary_iff (X := X) (A := G.paths)).mp h⟩
  exact ⟨q.size G.length,fun _ => trivial⟩

end WeakUnits.Rewriting.Incidence
