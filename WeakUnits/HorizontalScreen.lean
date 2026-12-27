module
public import WeakUnits.ThreeColumns
public import WeakUnits.StrictComputadTower

@[expose] public section

/-! # Reading total and middle columns in the free planar nerve -/

namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Stack Theta.GlobularTest
noncomputable section
namespace HorizontalScreen
variable {P : Rules} {Z : Three P} {C : Computad Z}
abbrev board : Stack.Board := columnRow (topGlobe 1).obj 3
abbrev row := columns 3 (disk 3 1)
abbrev small := columns 1 (topGlobe 1).obj

def panel (a b c : Cell P) : Label (free P).stack board where
  obj _ _ := ()
  col i := Chain.single (free P).vertical (if i.val = 0 then a else if i.val = 1 then b else c)
  src _ := rfl
  dst _ := rfl

theorem entries (p : Label (free P).stack board) :
    p.base.total = Cell.tensor (p.base.edge (0 : Fin 3))
      (Cell.tensor (p.base.edge (1 : Fin 3)) (p.base.edge (2 : Fin 3))) := by
  have v := (p.base.join 1 2 3 (by decide) (by decide) (by decide)).2
  exact (p.base.join 0 1 3 (by decide) (by decide) (by decide)).2.symm.trans
    (congrArg (Cell.tensor (P := P) (p.base.edge (0 : Fin 3))) v.symm)

theorem entry (a b c : Cell P) (i : Fin 3) :
    (panel a b c).base.edge i = if i.val = 0 then a else if i.val = 1 then b else c :=
  ((panel a b c).base_edge i).trans (Chain.single_total (free P).vertical _)

theorem panel_total (a b c : Cell P) :
    (panel a b c).base.total = a.tensor (b.tensor c) := by
  rw [entries,entry,entry,entry]
  rfl

theorem middle_entry (p : C.Face₂ board) :
    (show C.Globe₂ from C.two.res row.middle p).principal.val = p.panel.base.edge (1 : Fin 3) := by
  let f : Hom (topGlobe 2).obj board := small.middle
  have b := p.panel.inert_col (f := f)
    (show Support.Ordinal.Inert f.outer from fun i _ => Nat.add_comm i 1)
    (show Cross f.outer (0 : Fin 1) (1 : Fin 3) from ⟨by decide,by decide⟩)
  have h : (p.panel.pull f).string (0 : Fin 1) = p.panel.string (1 : Fin 3) :=
    b.trans ((free P).stack.enriched.hom.ident _)
  change (p.panel.pull f).base.edge (0 : Fin 1) = _
  exact ((p.panel.pull f).base_edge (0 : Fin 1)).trans
    ((congrArg Chain.total h).trans (p.panel.base_edge (1 : Fin 3)).symm)

theorem total_active : (Support.thetaSystem 2).active small.total :=
  ⟨⟨rfl,rfl⟩,fun _ _ _ => (Support.thetaSystem 1).active_id _⟩

theorem total_entry (p : C.Face₂ board) :
    (show C.Globe₂ from C.two.res row.total p).principal.val = p.panel.base.total :=
  p.panel.principal total_active

theorem total_src (p : C.Face₂ board) :
    (show C.Globe₂ from C.two.res row.total p).src = p.src :=
  Enriched.Boundary.Based.src_active (q := p) (f := small.total) total_active.1

end HorizontalScreen
end
end WeakUnits.Rewriting.Computad
