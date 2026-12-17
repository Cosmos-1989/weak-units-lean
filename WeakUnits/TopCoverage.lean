module
public import WeakUnits.LowerCoverage

@[expose] public section

/-! # The top globular layer is exactly the components of the specified fibre of X -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

noncomputable def pair (a : U.D.Frame) := U.D.topPair U.tower.lower a

theorem pair_side (a : U.D.Frame) (e : Bool) :
    (U.pair a).side e = U.D.lowerCell (U.D.flank a e) :=
  U.D.inj Tower.low₃ ((U.tower.top_embedding _).symm.trans
    ((U.D.topPair_face _ _ _).trans (U.D.lower_spec _).symm))

noncomputable def boundary (a : U.D.Frame) := TopPair.labelled (U.pair a) U.tower.map

theorem boundary_side (a : U.D.Frame) (e : Bool) :
    (U.boundary a).side e = U.label₃ (U.D.flank a e) :=
  (TopPair.labelled_side _ _ _).trans ((U.C.on_disks _ _).trans
    (congrArg (U.tower.cubes.label.app (x := disk₃)) (U.pair_side a e)))

noncomputable abbrev Fibre (a : U.D.Frame) := (topRim 3).fibre X (U.boundary a)

variable (a : U.D.Frame)

noncomputable def read (t : U.model.four.X a) :
    TopPair.Cells U.tower.nerve U.tower.lower (U.pair a) :=
  U.D.cells U.tower.lower t

theorem exists_cell (c : (U.Fibre a).components) :
    ∃ t, U.read a t = TopPair.realize U.tower.map (U.pair a) c :=
  (U.D.cells_bijective _ _).2 _

noncomputable def realize (c : (U.Fibre a).components) : U.model.four.X a :=
  (U.exists_cell a c).choose

theorem computes (c : (U.Fibre a).components) :
    U.read a (U.realize a c) = TopPair.realize U.tower.map (U.pair a) c :=
  (U.exists_cell a c).choose_spec

theorem one : Function.Injective (U.realize a) := by
  intro c d e
  apply (U.tower.fibres (U.pair a)).1
  rw [← U.computes,← U.computes,e]

theorem onto (t : U.model.four.X a) : ∃ c, U.realize a c = t := by
  obtain ⟨c,e⟩ := (U.tower.fibres (U.pair a)).2 (U.read a t)
  exact ⟨c,(U.D.cells_bijective U.tower.lower a).1 ((U.computes a c).trans e)⟩

noncomputable def component (t : U.model.four.X a) : (U.Fibre a).components :=
  (U.onto a t).choose

theorem realize_component (t) : U.realize a (U.component a t) = t :=
  (U.onto a t).choose_spec

theorem component_realize (c) : U.component a (U.realize a c) = c :=
  U.one a (U.realize_component a (U.realize a c))

end Representative
end WeakUnits.Rewriting.Construction
