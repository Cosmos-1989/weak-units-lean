module
public import Geometry.BoundaryTestInvariance
public import WeakUnits.LabelPathObject

@[expose] public section

/-! # The induced isomorphism of component presheaves fixes every lower cell -/
namespace WeakUnits.Geometry.Sites.Skeleton.Prescribed
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Direct
noncomputable section
variable {n : ℕ} {N : SetPre (theta n)} {T U : Pre (theta (n+1))}
  (a : Transform N.const (T.pull (Reduction.top n).i))
  (b : Transform N.const (U.pull (Reduction.top n).i))

variable {F G : SSet.{0}} {f : F ⟶ G}

theorem component_bijection (e : Pasting.HEquiv (extract f)) :
    Function.Bijective (SSet.mapπ₀ f) := by
  constructor
  · intro x y h
    obtain ⟨u,rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨v,rfl⟩ := SSet.π₀.mk_surjective y
    exact congrArg (Small.components F)
      (e.one (x := u) (y := v) ((Small.components G).injective h))
  intro y
  obtain ⟨v,rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨u,t⟩ := e.onto v
  exact ⟨SSet.π₀.mk u,congrArg (Small.components G) t⟩

abbrev identity (N : SetPre (theta n)) := (SetIso.refl N).to
variable (v : Transform T U) (s : a.thenMap (v.pull (Reduction.top n).i) =
    (identity N).const.thenMap b)
  (k : InjectiveFibrant T) (l : InjectiveFibrant U)
  (u : ∀ x, Pasting.HEquiv (v.val x))

include k l u in
theorem same_lower_weak : pointwise _ (change a b (identity N) v s) := by
  have d : Fibrant (simplicial N.const) := (fibrant_iff _).mpr (DiscreteTarget.fibrant N)
  have r : Fibrant (simplicial T) := (fibrant_iff _).mpr k
  have t : Fibrant (simplicial U) := (fibrant_iff _).mpr l
  refine (Label.change_weak (thetaBasis n) (arrowOf a b (identity N).const v s)
    d r d t ?_ ((pointwise_fibrant (transform v) r t).mpr u)).1
  exact (pointwise_fibrant (transform (identity N).const) d d).mpr
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩)

include k l in
theorem fibres_fibrant : Fibrant (apex a) ∧ Fibrant (apex b) :=
  ⟨apex_fibrant (thetaBasis n) (P a) ((fibrant_iff _).mpr (DiscreteTarget.fibrant N))
      ((fibrant_iff _).mpr k),
    apex_fibrant (thetaBasis n) (P b) ((fibrant_iff _).mpr (DiscreteTarget.fibrant N))
      ((fibrant_iff _).mpr l)⟩

def unchanged : SetIso (nerve a) (nerve b) :=
  let h := fibres_fibrant a b k l
  let e := (pointwise_fibrant _ h.1 h.2).mp (same_lower_weak a b v s k l u)
  (classesMap (change a b (identity N) v s)).iso
    (fun x => (component_bijection (f := (change a b (identity N) v s).app (op x)) (e x)).1)
    (fun x => (component_bijection (f := (change a b (identity N) v s).app (op x)) (e x)).2)

theorem unchanged_lower :
    (lower a).to.seq ((unchanged a b v s k l u).to.pull (Reduction.top n).i) = (lower b).to :=
  lower_natural a b (identity N) v s

end
end WeakUnits.Geometry.Sites.Skeleton.Prescribed
