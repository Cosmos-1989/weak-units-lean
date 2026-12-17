module
public import WeakUnits.SelectedFrame

@[expose] public section

/-! # Globular structures obtained by taking every generating lift, then fixing top boundaries -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}

open Cells Computad.Ambient

structure Representative (X : Pre (theta 4)) where
  tower : Tower X
  fibrant : SegalFibrant (Support.thetaSystem 4) X
  truncated : (topRim 3).ZeroFibres X

namespace Representative

noncomputable def build (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) : Representative X := ⟨generate f,f,k⟩

variable (U : Representative X)

noncomputable abbrev C := U.tower.base
noncomputable def D : U.C.Ambient where
  nerve := U.tower.nerve
  strict := (U.tower.conclusion U.fibrant U.truncated).strict
  include₃ := U.tower.emb₃
  inj := U.tower.one₃
  surj := U.tower.onto₃

noncomputable def model : Four := U.D.selected

noncomputable def label₀ (t : U.model.O) : V X disk₀ := t

noncomputable def label₁ {a : Pair U.C} (t : Positive a) : V X disk₁ :=
  U.tower.edges.label.app (x := disk₁) t.path

noncomputable def label₂ {a : U.D.Boundary} (p : U.D.Diagram a) : V X disk₂ :=
  U.tower.boxes.label.app (x := disk₂) p.grid

noncomputable def label₃ {a : U.D.Shell} (p : U.D.changes.X a) : V X disk₃ :=
  U.tower.cubes.label.app (x := disk₃) (U.D.lowerCell p)

theorem vertices (t : V X disk₀) : ∃ u, U.label₀ u = t := ⟨t,rfl⟩

theorem sides₁ {a} (t : Positive (C := U.C) a) (e : Bool) :
    (X.level 0).res (faces₁.face e) (U.label₁ t) =
      U.label₀ (if e then a.tgt else a.src) := by
  have h := (U.tower.edges.label.natural (faces₁.face e) t.path).symm
  refine h.trans ((congrArg (U.tower.edges.label.app (x := disk₀)) (U.C.path_side t.path e)).trans
    ((U.tower.edges.start _).trans ?_))
  cases e
  · exact t.src
  exact t.dst

theorem paths (a : Pair U.C) (v : V X disk₁)
    (h : ∀ e : Bool, (X.level 0).res (faces₁.face e) v =
      U.label₀ (if e then a.tgt else a.src)) :
    ∃ t : Positive a, U.label₁ t = v := by
  obtain ⟨p,w,l,r,k⟩ := U.tower.edges.covers a.src a.tgt v (h false) (h true)
  exact ⟨⟨p,l,r,w⟩,k⟩

theorem sides₂ {a : U.D.Boundary} (p : U.D.Diagram a) (e : Bool) :
    (X.level 0).res (faces₂.face e) (U.label₂ p) = U.label₁ (U.D.entry a e) := by
  have h := (U.tower.boxes.label.natural (faces₂.face e) p.grid).symm
  have k : U.C.two.res (faces₂.face e) p.grid =
      U.C.second.inc.app (x := disk₁) (U.D.entry a e).path :=
    (U.C.diagram_side p.grid e).trans (congrArg U.C.second.inc.app (U.D.edge_entry p e))
  exact h.trans ((congrArg (U.tower.boxes.label.app (x := disk₁)) k).trans
    (congrArg (fun f : NatMap U.C.one (X.level 0) => f.app (x := disk₁) (U.D.entry a e).path)
      U.tower.boxes.extension.lower))

end Representative
end WeakUnits.Rewriting.Construction
