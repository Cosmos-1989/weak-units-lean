module
public import Geometry.RealizedPathMap
public import Geometry.RealizedComponents

@[expose] public section

/-! # Realized paths reflect components of the fixed-endpoint Kan path complex -/
namespace WeakUnits.Geometry.PathRealization
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd fibre)
open Pasting.Fillers (head finish basepoint between finish_kan)
noncomputable section
variable {X : Pasting.Simp} {x y : X.obj 0}
open Holonomy

theorem over_segment (v : (between x y).obj 0) :
    (realize (finish x)).hom.comp (segment (step v)).toContinuousMap =
      (evaluate x y (vertex _ v)).toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  exact (atSimplex_map (finish x) (step v) (StdSimplex.homeomorphI.symm t)).trans
    (on_vertex v t).symm

theorem reflects (k : KanObject X) {v w : (between x y).obj 0}
    (h : (evaluate x y (vertex _ v)).Homotopic (evaluate x y (vertex _ w))) :
    (between x y).cls v = (between x y).cls w := by
  let a : KanFibration (finish x) := finish_kan k x
  let d := frames a v.val
  let u := (finish x).app (step w)
  have l : ((realize (finish x)).hom.comp (segment (step v)).toContinuousMap).HomotopicRel
      (segment u).toContinuousMap {0,1} := by
    rw [over_segment v,← show (evaluate x y (vertex _ w)).toContinuousMap =
      (segment u).toContinuousMap from ContinuousMap.ext (on_vertex w)]
    exact h
  have q := d.along_homotopy a (segment (step v)) u l
  have r := d.along a (step w)
  rw [start,stop] at q r
  have e : d.tag v.val = d.tag w.val :=
    (d.action a u).injective (q.symm.trans r)
  have t : (finish x).app w.val = (finish x).app v.val :=
    Eq.trans w.property (Eq.symm v.property)
  exact Arc.to_fibre (d.faithful rfl t e)

theorem of_joined {Z : Type} [TopologicalSpace Z] {a b : Z} {u v : Path a b}
    (h : Joined u v) : u.Homotopic v := by
  obtain ⟨q⟩ := h
  refine ⟨{ toFun := fun z => q z.1 z.2
            continuous_toFun := by fun_prop
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := ?_ }⟩
  · exact congrArg (fun p : Path a b => p t) q.source
  · exact congrArg (fun p : Path a b => p t) q.target
  intro s t ht
  rcases ht with rfl | ht
  · exact (q s).source.trans u.source.symm
  exact (show t = 1 from ht) ▸ (q s).target.trans u.target.symm

end
end WeakUnits.Geometry.PathRealization
