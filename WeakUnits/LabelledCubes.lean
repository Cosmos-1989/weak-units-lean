module
public import WeakUnits.LabelledPlane
public import WeakUnits.SelectedDiagrams

@[expose] public section

/-! # Generating replacements at every selected parallel pair -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}

structure ParallelDiagrams (A : Paths X) where
  side : Bool → A.plane.Globe₂
  selected : ∀ e, (side e).principal.val.Selected
  src : (side false).principal.val.src = (side true).principal.val.src
  dst : (side false).principal.val.dst = (side true).principal.val.dst

variable {A : Paths X}

namespace ParallelDiagrams
variable (p : ParallelDiagrams A)

noncomputable def path (e) := (p.side e).principal.val.rep.choose

theorem represents (e) : Cell.ofPath (p.path e) = (p.side e).principal.val :=
  (p.side e).principal.val.rep.choose_spec.symm

theorem full (e) : Full (p.path e).src (p.path e).steps :=
  Cell.Selected.rep ((p.represents e).symm ▸ p.selected e)

theorem source (e) : (p.path e).src = (p.side false).principal.val.src := by
  exact (congrArg Cell.src (p.represents e)).trans (by cases e; rfl; exact p.src.symm)

theorem target (e) : (p.path e).dst = (p.side false).principal.val.dst := by
  exact (congrArg Cell.dst (p.represents e)).trans (by cases e; rfl; exact p.dst.symm)

end ParallelDiagrams

structure Filler (B : Plane A) extends ParallelDiagrams A where
  image : V X disk₃
  faces : ∀ e, (X.level 0).res (faces₃.face e) image = B.label.app (x := disk₂) (side e)

namespace Plane
variable (B : Plane A)

noncomputable def shape : Signature A.rules.Edge where
  Box := Filler B
  input j := (j.side false).principal.val.src
  output j := (j.side false).principal.val.dst
  positive j := (j.selected false).positive.1
  coPositive j := (j.selected false).positive.2

noncomputable def three : Three A.rules where
  shape := B.shape
  side e := ⟨fun j : Filler B => j.path e,fun j : Filler B => j.source e,fun j : Filler B => j.target e⟩
  full e := fun j : Filler B => by
    change Full (j.side false).principal.val.src (j.path e).steps
    rw [← j.source e]
    exact j.full e

theorem legal : (graph X).Legal B.shape := by
  intro j
  change Filler B at j
  let t := (j.side false).principal
  exact ⟨_,_,t.property,(Cell.walk t.val A.legal _ _).mp t.property⟩

noncomputable def space : Computad B.three := ⟨graph X,A.legal,B.legal⟩

theorem ends (j : Filler B) (e) : B.space.cube_end j e = j.side e := by
  let u := B.space.cube_end j e
  let v := j.side e
  have h : u.principal.val = v.principal.val :=
    (B.space.cube_boundary j e).trans (j.represents e)
  have w : (graph X).Walk u.src v.principal.val.src u.dst :=
    (congrArg Cell.src h) ▸ u.principal.property
  have r := w.endpoints v.principal.property (j.selected e).positive.1
  exact Based.same (Stack.Label.globe_ext h) 0 (Nat.zero_le _) r.1

theorem fits : B.space.third.Fits faces₃ B.label (fun j : Filler B => j.image) := by
  constructor
  intro j e
  exact (Filler.faces j e).trans (congrArg (B.label.app (x := disk₂)) (B.ends j e).symm)

end Plane
end WeakUnits.Rewriting.Construction
