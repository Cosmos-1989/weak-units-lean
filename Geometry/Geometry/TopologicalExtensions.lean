module
public import Geometry.RestrictionTracks

@[expose] public section

/-! # A continuous family of ordinary path lifts with the prescribed parametrization -/
namespace WeakUnits.Geometry.RelativePaths
open CategoryTheory Opposite
open scoped Simplicial unitInterval
open Pasting Holonomy
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {p : Pasting.Map X Y}
    {e : Fin 2 → X.obj 0} {u : Y.obj 1}
open Arc (border across)
open Fillers.FixedMaps (maps push overAt ground restore)
open Theta.Indexed (Extensions)
open Fillers (between basepoint finish)
variable {n m : ℕ}
open PathRealization

theorem evaluated (h : ∀ j, p.app (e j) = atEnd u j) (t : I) :
    asPath (fun j => p.app (e j)) (evaluationPoint h) t = Holonomy.segment u t := by
  let a := fun j => p.app (e j)
  have r : basedHomeo a (evaluationPoint h) =
      vertex _ ((toBased a).app (original p e u h)) := atSimplex_map (toBased a) _ _
  change PathRealization.evaluate _ _ (basedHomeo a (evaluationPoint h)) t = _
  rw [r,on_vertex]
  have l : Cylinder.meet (Cylinder.const 1 1) (Arrow.ident 1) = Arrow.ident 1 :=
    Arrow.ext fun i h => Nat.min_eq_right h
  have k : (finish (a 0)).app (step ((toBased a).app (original p e u h))) = u := by
    change Y.act (Cylinder.meet (Cylinder.const 1 1) (Arrow.ident 1)) u = u
    rw [l,Y.ident]
  exact congrArg (fun w => Holonomy.segment w t) k

def solutions (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) (u : Y.obj 1) :
    Set (Path (vertex X (e 0)) (vertex X (e 1))) :=
  {q | ∀ t : I, realize p (q t) = Holonomy.segment u t}

theorem lands (h : ∀ j, p.app (e j) = atEnd u j)
    (z : space (Extensions p e u)) :
    asPath e (solutionFibre h z).val ∈ solutions p e u := by
  intro t
  have r : restrict p e (solutionFibre h z).val = evaluationPoint h :=
    (solutionFibre h z).property
  rw [natural_path,r,evaluated]

def solutionMap (h : ∀ j, p.app (e j) = atEnd u j) :
    C(space (Extensions p e u),solutions p e u) :=
  ⟨fun z => ⟨asPath e (solutionFibre h z).val,lands h z⟩,
    ((asPath e).continuous.comp
      (continuous_subtypeVal.comp (solutionFibre h).continuous)).subtype_mk (lands h)⟩

theorem nonempty_iff (k : KanFibration p) (h : ∀ j, p.app (e j) = atEnd u j) :
    Nonempty (space (Extensions p e u)) ↔ Nonempty (solutions p e u) := by
  refine ⟨Nonempty.map (solutionMap h),?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨w,a,v⟩ := (continuous_iff k).mp (show ContinuousSolution p e u from ⟨q,hq⟩)
  let z := vertex _ (pathVertex e w (fun i => (a i).symm))
  have l : restrict p e z = evaluationPoint h := by
    refine (atSimplex_map (push (Theta.Indexed.endpoints p e)) _ _).trans ?_
    apply congrArg (vertex _)
    apply Subtype.ext
    apply Pasting.Map.ext
    rintro m ⟨s,t⟩
    exact (p.natural s w).trans (congrArg (Y.act s) v)
  exact ⟨(solutionFibre h).symm ⟨z,l⟩⟩

end
end WeakUnits.Geometry.RelativePaths
