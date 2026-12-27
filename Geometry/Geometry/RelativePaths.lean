module
public import Geometry.SpacesOfLifts
public import Geometry.DetectedEdges
public import WeakUnits.NestedPaths

@[expose] public section

/-! # Continuous lifts and deformations over prescribed paths -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace RelativePaths
open Pasting.Arc (atEnd border)
open Pasting.Fillers.FixedMaps (maps push)
open Theta.Indexed (Extensions endpoints)
open Theta.Site.PathRestriction (Solves)
variable {p : Pasting.Map X Y} {e : Fin 2 → X.obj 0}

abbrev fixed (e : Fin 2 → X.obj 0) := space (maps (border e))

abbrev restrict (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) :
    C(fixed (X := X) e,fixed (X := Y) (fun j => p.app (e j))) :=
  (realize (push (endpoints p e))).hom

/-- An extension on the nose, including the given parametrization of
the edge in the old diagram. -/
def ContinuousSolution (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) (g : Y.obj 1) :=
  ∃ q : Path (vertex X (e 0)) (vertex X (e 1)),
    ∀ t : I, realize p (q t) = Holonomy.segment g t

theorem of_edge {q : X.obj 1} {g : Y.obj 1}
    (h : ∀ j, atEnd q j = e j) (a : p.app q = g) : ContinuousSolution p e g := by
  subst g
  exact ⟨(Holonomy.segment q).cast (congrArg (vertex X) (h 0).symm)
    (congrArg (vertex X) (h 1).symm),
    fun t => atSimplex_map p q (StdSimplex.homeomorphI.symm t)⟩

structure Result (p : Pasting.Map X Y) (e : Fin 2 → X.obj 0) : Prop where
  simplicial : Solves p e
  deformation : Nonempty (Fibrewise.Splitting (restrict p e))
  point : ∀ y, ContractibleSpace (restrict p e ⁻¹' {y})
  lifts : ∀ {D : Type} [TopologicalSpace D]
    (a : C(D,fixed (X := Y) (fun j => p.app (e j)))),
    ContractibleSpace (Fibrewise.Lifts (restrict p e) a)
  prescribed : ∀ g : Y.obj 1, (∀ j, p.app (e j) = atEnd g j) →
    ContinuousSolution p e g ∧ ContractibleSpace (space (Extensions p e g))

theorem realize_solutions (w : Solves p e) : Result p e := by
  let s := Fibrewise.split w.1
  refine ⟨w,⟨s⟩,s.contractible,fun a => s.lifts_contractible a,?_⟩
  intro g h
  obtain ⟨⟨q,c,t⟩,u,_⟩ := w.2 g h
  exact ⟨of_edge c t,acyclic_space u⟩

end RelativePaths

end
end WeakUnits.Geometry
