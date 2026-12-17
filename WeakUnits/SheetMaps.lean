module
public import WeakUnits.BlockReading

@[expose] public section

/-! # From products of flags to actual restrictions in dimension three -/
namespace WeakUnits.Rewriting.Strict3.Presentation
open Interval Theta Stack CutMaps
variable {E : Type} {M : Strict3 E} {a : M.high.hom} {p q : M.Presentation a}

def Refines (p q : M.Presentation a) :=
  ∃ f : Hom p.shape q.shape, (Support.thetaSystem 3).active f ∧ q.label.pull f = p.label

def all (M : Strict3 E) (a : M.high.hom) : Thin where
  Obj := M.Presentation a
  le := Refines
  refl p := ⟨_,(Support.thetaSystem 3).active_id _,p.label.ident⟩
  trans := by
    rintro p q r ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,(Support.thetaSystem 3).active_mul h k,
      (Enriched.Panel.comp f g r.label).symm.trans ((congrArg (Sheet.pull f) d).trans e)⟩

theorem lower {f : Hom p.shape q.shape} (u : (Support.thetaSystem 3).active f)
    (e : q.label.pull f = p.label) : p.base.Refines q.base :=
  ⟨Roof.project f,Roof.project_active u,(q.label.down_pull u).symm.trans (congrArg Sheet.down e)⟩

abbrev Maps (p q : M.Presentation a) (e : p.base.Refines q.base) :=
  Roof.Routes (X := p.shape) (Y := q.shape) e.map

theorem recovers (D : Grid M.high.vertical M.high.row) {f : Hom p.shape q.shape}
    (u : (Support.thetaSystem 3).active f) (h : q.label.pull f = p.label)
    (e : p.base.Refines q.base) : ∃ t : Maps p q e, Roof.rise t = f :=
  Roof.lift (e.unique D (Roof.project_active u) ((q.label.down_pull u).symm.trans
    (congrArg Sheet.down h)))

variable {e : p.base.Refines q.base} {d : Maps p q e}

theorem actual_base (h : Roof.Active d) :
    (q.label.pull (Roof.rise d)).down = p.label.down := by
  erw [Sheet.down_pull _ (Roof.active_rise e.active h),Roof.outer_rise]
  exact e.value

theorem actual_total (h : Roof.Active d) (i : Place p.shape.down) :
    (((q.label.pull (Roof.rise d)).side i.1).string i.2).total = p.label.down.tile i :=
  (((q.label.pull _).side i.1).base_edge i.2).symm.trans
    (congrArg (fun a => Label.tile a i) (actual_base h))

theorem by_strings {x y : M.Sheet p.shape} (h : x.down = y.down)
    (g : ∀ i : Place p.shape.down, (x.side i.1).string i.2 = (y.side i.1).string i.2) :
    x = y := by
  refine Enriched.Panel.ext (fun _ _ => rfl) ?_
  intro i
  refine Enriched.Panel.ext (A := M.inside) ?_ (fun j => g ⟨i,j⟩)
  intro j t
  have e : (x.side i).base = (y.side i).base := congrArg (fun v => Label.string v i) h
  exact ((x.side i).base_vertex j t).symm.trans
    ((congrArg (fun r => Chain.vertex r j t) e).trans ((y.side i).base_vertex j t))

end WeakUnits.Rewriting.Strict3.Presentation
