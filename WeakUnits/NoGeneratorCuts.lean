module
public import WeakUnits.FreeArrows
public import WeakUnits.ConicalTransport

@[expose] public section

/-! # Proper subdivisions detect the generating arrows -/

namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Enriched Boundary Computad Construction
open Theta.GlobularTest IntrinsicTower Computad.HorizontalScreen
noncomputable section

namespace Computad
variable {P : Rules} {Z : Three P} (C : Computad Z)

theorem edge_indivisible (i : P.Edge) (p : Fibre C.graph.nerve₁ (C.pathStep.generator i)) :
    ¬ p.Proper := by
  let G := C.graph
  have eq : G.letter₁ i = C.pathStep.generator i :=
    (G.nerve₁.ident (x := (topGlobe 1).obj) (G.letter₁ i)).symm
  have l := (G.criterion (X := p.shape) p.label _).mp (p.over.trans eq.symm)
  let q : Column G.paths (Incidence.Arrow.edge G i) :=
    ⟨Shape.len p.shape,p.label,l.trans (G.letter₁_val _),
      (ordinary_iff (X := p.shape) (A := G.paths)).mp p.nd⟩
  exact fun v => v ⟨q.size G.length,fun _ => trivial⟩

theorem box_indivisible (i : P.Box) (p : Fibre C.nerve₂ (C.planeStep.generator i)) :
    ¬ p.Proper :=
  fun v => v (C.box_only (X := p.shape) p.label p.nd (i := i)
    (p.over.trans (C.nerve₂.ident (C.letter₂ i))))

theorem cube_indivisible (i : Z.shape.Box) (p : Fibre C.nerve₃ (C.spaceStep.generator i)) :
    ¬ p.Proper :=
  fun v => v (C.cube_only (Y := p.shape) p.label p.nd (z := i)
    (p.over.trans (C.nerve₃.ident (C.letter₃ i))))

end Computad

namespace FreeTower
open Join CutMaps
variable (X : FreeTower)

theorem conical₁ (x : X.Arrow₁) (a : X.composite₁ x) :
    Conical (Fibre.proper X.nerve₁ x) :=
  (Fibre.exchangeProper X.present₁.iso rfl).conical
    (X.model.graph.path_proper (X.read₁ x) ((X.fresh₁ x).mp a)).1

theorem indivisible₁ (i : X.E) (p : Fibre X.nerve₁ (X.t i)) : ¬ p.Proper :=
  X.model.edge_indivisible i
    (Fibre.image X.present₁.iso (X.present₁.generator i) p)

theorem admits_cut₁ (x : X.Arrow₁) (a : X.genuine₁ x) :
    Nonempty (Fibre.proper X.nerve₁ x).Obj ↔ ∀ i, X.t i ≠ x := by
  constructor
  · rintro ⟨p⟩ i rfl
    exact X.indivisible₁ i p.val p.property
  exact fun u => Covering.inhabited (X.conical₁ x ⟨a,u⟩)

theorem conical₂ (x : X.Arrow₂) (a : X.composite₂ x) :
    Conical (Fibre.proper X.nerve₂ x) :=
  (Fibre.exchangeProper X.present₂.iso rfl).conical
    (X.model.plane_proper (X.read₂ x) ((X.fresh₂ x).mp a)).1

theorem indivisible₂ (i : X.I) (p : Fibre X.nerve₂ (X.s i)) : ¬ p.Proper :=
  X.model.box_indivisible i
    (Fibre.image X.present₂.iso (X.present₂.generator i) p)

theorem admits_cut₂ (x : X.Arrow₂) (a : X.genuine₂ x) :
    Nonempty (Fibre.proper X.nerve₂ x).Obj ↔ ∀ i, X.s i ≠ x := by
  constructor
  · rintro ⟨p⟩ i rfl
    exact X.indivisible₂ i p.val p.property
  exact fun u => Covering.inhabited (X.conical₂ x ⟨a,u⟩)

theorem conical₃ (x : X.Arrow₃) (a : X.composite₃ x) :
    Conical (Fibre.proper X.nerve₃ x) :=
  (Fibre.exchangeProper X.present₃.iso rfl).conical
    (X.model.spatial_proper (X.read₃ x) ((X.fresh₃ x).mp a)).1

theorem indivisible₃ (i : X.J) (p : Fibre X.nerve₃ (X.u i)) : ¬ p.Proper :=
  X.model.cube_indivisible i
    (Fibre.image X.present₃.iso (X.present₃.generator i) p)

theorem admits_cut₃ (x : X.Arrow₃) (a : X.genuine₃ x) :
    Nonempty (Fibre.proper X.nerve₃ x).Obj ↔ ∀ i, X.u i ≠ x := by
  constructor
  · rintro ⟨p⟩ i rfl
    exact X.indivisible₃ i p.val p.property
  exact fun u => Covering.inhabited (X.conical₃ x ⟨a,u⟩)

end FreeTower

end
end WeakUnits.Rewriting
