module
public import WeakUnits.Representative

@[expose] public section

/-! # Vertexwise coverage over every selected boundary below dimension four -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

noncomputable def pathPair (a : U.D.Boundary) : ParallelPaths X where
  side e := (U.D.entry a e).path
  nonempty e := (U.D.entry a e).ne
  src := (U.D.left a).src.trans (U.D.right a).src.symm
  dst := (U.D.left a).dst.trans (U.D.right a).dst.symm

theorem diagrams (a : U.D.Boundary) (t : V X disk₂)
    (h : ∀ e, (X.level 0).res (faces₂.face e) t = U.label₁ (U.D.entry a e)) :
    ∃ p : U.D.Diagram a, U.label₂ p = t := by
  obtain ⟨i,r,k⟩ := U.tower.boxes.covers (U.pathPair a) t h
  let g := U.C.letter₂ i
  have s : g.principal.val.Selected := by
    unfold g
    erw [U.C.letter₂_val]
    exact .box _
  exact ⟨⟨g,(U.C.box_side i false).trans (r false),(U.C.box_side i true).trans (r true),s⟩,k⟩

theorem sides₃ {a : U.D.Shell} (p : U.D.changes.X a) (e : Bool) :
    (X.level 0).res (faces₃.face e) (U.label₃ p) = U.label₂ (U.D.edgeGrid a e) := by
  have l := U.D.lower_spec p
  have k : U.C.three.res (faces₃.face e) (U.D.lowerCell p) =
      U.C.third.inc.app (x := disk₂) (U.D.edgeGrid a e).grid := by
    apply U.D.inj Tower.low₂
    exact (U.D.include₃.natural _ _).trans ((congrArg (U.D.nerve.res (faces₃.face e)) l).trans
      (U.D.change_face p e))
  exact (U.tower.cubes.label.natural _ _).symm.trans
    ((congrArg U.tower.cubes.label.app k).trans (U.tower.cubes.image₂ _))

noncomputable def diagramPair (a : U.D.Shell) : ParallelDiagrams U.tower.edges where
  side e := (U.D.edgeGrid a e).grid
  selected e := (U.D.edgeGrid a e).chosen
  src := (U.D.frontGrid a).input.trans (U.D.backGrid a).input.symm
  dst := (U.D.frontGrid a).output.trans (U.D.backGrid a).output.symm

theorem changes (a : U.D.Shell) (t : V X disk₃)
    (h : ∀ e, (X.level 0).res (faces₃.face e) t = U.label₂ (U.D.edgeGrid a e)) :
    ∃ p : U.D.changes.X a, U.label₃ p = t := by
  obtain ⟨i,g,k⟩ := U.tower.cubes.generates (U.diagramPair a) t h
  obtain ⟨p,e⟩ := U.D.admits a i g
  have c : U.D.lowerCell p = U.C.letter₃ i :=
    U.D.inj Tower.low₃ ((U.D.lower_spec p).trans e)
  exact ⟨p,(congrArg (U.tower.cubes.label.app (x := disk₃)) c).trans
    ((U.C.on_disks _ _).symm.trans k)⟩

end Representative
end WeakUnits.Rewriting.Construction
