module
public import Geometry.FrameOnPaths

@[expose] public section

/-! # Detecting the endpoint component from the relative class of the projected path -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd)
noncomputable section
namespace Frames
open Tagged
variable {T : Type} {m n : ℕ} {X Y : Pasting.Simp} {p : Pasting.Map X Y}
  (k : KanFibration p) {c : Y.components} (d : Frames p c T)

theorem start_detector {Z : Pasting.Simp} {G : Type} [Group G]
    (u : Cocycle Z G) (v : Z.obj 1) (t : I) :
    u.detector (segment v t) = proj (u.arc v t) :=
  u.formula v (StdSimplex.homeomorphI.symm t)

theorem along_homotopy {x y : X.obj 0} (q : Path (vertex X x) (vertex X y))
    (u : Y.obj 1) (h : ((realize p).hom.comp q.toContinuousMap).HomotopicRel
      (segment u).toContinuousMap {0,1}) :
    d.tag x = d.action k u (d.tag y) := by
  let t := d.cocycle k
  let a := t.detector.comp ((realize p).hom.comp q.toContinuousMap)
  let b := t.detector.comp (segment u).toContinuousMap
  have s : b 0 = proj (mark 1) :=
    (start_detector t u 0).trans (congrArg proj (t.arc u).source)
  have j : a.HomotopicRel b {0,1} := h.comp_continuousMap _
  have l : a 0 = proj (mark 1) := (j.fst_eq_snd (.inl rfl)).trans s
  have e : (t.arc u).toContinuousMap = cover.liftPath b (mark 1) s :=
    (cover.eq_liftPath_iff' s).mpr
      ⟨funext fun i => (start_detector t u i).symm,(t.arc u).source⟩
  have z : cover.liftPath a (mark 1) l 1 = mark (t.edge u) :=
    (cover.liftPath_apply_one_eq_of_homotopicRel j _ l s).trans
      ((congrArg (fun f : C(I,_) => f 1) e.symm).trans (t.arc u).target)
  let w : Path (mark 1) (mark (t.edge u)) :=
    ⟨cover.liftPath a (mark 1) l,cover.liftPath_zero a _ l,z⟩
  exact d.along_path k q w fun i => (congrFun (cover.liftPath_lifts a _ l) i).symm

end Frames
end
end WeakUnits.Geometry.Holonomy
