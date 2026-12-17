module
public import WeakUnits.GlobeCoverage
public import WeakUnits.PositiveAmbient
public import WeakUnits.PositivePullback

@[expose] public section

/-! # A natural span of spaces on the positive site for the selected model -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj}

noncomputable def grids : Selection (site 4) U.D.nerve :=
  ⟨fun t => U.D.admissible t,U.D.restriction⟩

noncomputable abbrev bridge := U.grids.preimage U.tower.span.toPi
noncomputable abbrev left := U.grids.snd U.tower.span.toPi
noncomputable def right : Mor U.bridge (Theta.Positive.restrict (site 4) X) :=
  (U.grids.fst U.tower.span.toPi).seq (arrow _ (assignedMap U.tower.map))

theorem weak (x : (theta 4).Obj) : Pasting.TrivialFibration (U.left.val x) :=
  U.grids.trivial _ _ ((U.tower.conclusion U.fibrant U.truncated).weak x)

/-- At every low shape the left leg even has singleton point inverses
in each simplicial degree. -/
theorem unique (l : (height 4).low x) (n) : Function.Injective (@(U.left.val x).app n) :=
  fun _ _ e => Subtype.ext ((height _).low_inj U.tower.project l n
    (congrArg (fun t : U.grids.Grid x => t.val) e))

def Corresponds (t : U.D.nerve.obj x) (v : V X x) : Prop :=
  ∃ q : (U.bridge.obj x).obj 0, ((U.left.val x).app q).val = t ∧ (U.right.val x).app q = v

theorem lower (t : U.C.three.obj x) (h : U.D.admissible (U.tower.emb₃.app t)) :
    U.Corresponds (U.tower.emb₃.app t) (U.tower.cubes.label.app t) :=
  ⟨⟨(((height 4).lift U.tower.project).val x).app (m := 0) t,h⟩,rfl,U.tower.atPoint t⟩

theorem agrees₀ (t : U.model.O) :
    U.Corresponds (x := disk₀) (U.D.include₀.app (x := disk₀) t) (U.labels.point t) := by
  let s := U.C.third.inc.app (U.C.second.inc.app (U.C.first.inc.app (x := disk₀) t))
  obtain ⟨q,e,h⟩ := U.lower s (U.D.point t)
  exact ⟨q,e,h.trans (U.tower.cubes.image₀ t)⟩

theorem agrees₁ {a : Pair U.C} (t : Computad.Ambient.Positive a) :
    U.Corresponds (x := disk₁) (U.D.include₁.app (x := disk₁) t.path) (U.labels.edge t) := by
  let s := U.C.third.inc.app (U.C.second.inc.app (x := disk₁) t.path)
  obtain ⟨q,e,h⟩ := U.lower s (U.D.edge t)
  exact ⟨q,e,h.trans (U.tower.cubes.image₁ (x := disk₁) t.path)⟩

theorem agrees₂ {a : U.D.Boundary} (t : U.D.Diagram a) :
    U.Corresponds (x := disk₂) (U.D.include₂.app (x := disk₂) t.grid) (U.labels.diagram t) := by
  let s := U.C.third.inc.app (x := disk₂) t.grid
  obtain ⟨q,e,h⟩ := U.lower s (U.D.plane t)
  exact ⟨q,e,h.trans (U.tower.cubes.image₂ (x := disk₂) t.grid)⟩

theorem agrees₃ {a : U.D.Shell} (t : U.D.changes.X a) :
    U.Corresponds (x := disk₃) (U.D.change t) (U.labels.change t) := by
  rw [← U.D.lower_spec]
  exact U.lower (x := disk₃) (U.D.lowerCell t) (by
    change U.D.admissible (x := disk₃) (U.D.include₃.app (x := disk₃) (U.D.lowerCell t))
    rw [U.D.lower_spec]
    exact U.D.cube t)

end Representative
end WeakUnits.Rewriting.Construction
