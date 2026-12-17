module
public import WeakUnits.TopCoverage

@[expose] public section

/-! # Strict composition and coverage of the globe fibres of a four-dimensional Segal space -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

open Rewriting.Computad Rewriting.Construction

def Layer.Ends.side {L : Layer S} (a : L.Ends) (e : Bool) : L.X a.wall :=
  if e then a.tgt else a.src

/-- The globe data of a labelling. All surjectivity tests in degrees
one through three are made over fixed pairs of cells of the source. -/
structure GlobeLabels (A : Four.{0}) (X : Pre (theta 4)) where
  point : A.O → V X disk₀
  edge : ∀ {a}, A.one.X a → V X disk₁
  diagram : ∀ {a}, A.two.X a → V X disk₂
  change : ∀ {a}, A.three.X a → V X disk₃
  edge_side : ∀ {a} (t : A.one.X a) e,
    (X.level 0).res (faces₁.face e) (edge t) = point (a.side e)
  diagram_side : ∀ {a} (t : A.two.X a) e,
    (X.level 0).res (faces₂.face e) (diagram t) = edge (a.side e)
  change_side : ∀ {a} (t : A.three.X a) e,
    (X.level 0).res (faces₃.face e) (change t) = diagram (a.side e)
  boundary : A.three.Ends → ParallelPair (Support.thetaSystem 4) disk₃ (X.level 0)
  top_side : ∀ a e, (boundary a).side e = change (a.side e)
  cell : ∀ a, A.four.X a → ((topRim 3).fibre X (boundary a)).components

variable {A : Four.{0}} {X : Pre (theta 4)}

structure GlobeLabels.Covers (L : GlobeLabels A X) : Prop where
  objects : ∀ t, ∃ v, L.point v = t
  edges : ∀ (a : (Cells.objects A.O).Ends) (t : V X disk₁),
    (∀ e, (X.level 0).res (faces₁.face e) t = L.point (a.side e)) →
      ∃ v : A.one.X a, L.edge v = t
  diagrams : ∀ (a : A.one.Ends) (t : V X disk₂),
    (∀ e, (X.level 0).res (faces₂.face e) t = L.edge (a.side e)) →
      ∃ v : A.two.X a, L.diagram v = t
  changes : ∀ (a : A.two.Ends) (t : V X disk₃),
    (∀ e, (X.level 0).res (faces₃.face e) t = L.diagram (a.side e)) →
      ∃ v : A.three.X a, L.change v = t
  cells : ∀ a, Function.Injective (L.cell a) ∧ ∀ t, ∃ v, L.cell a v = t

end WeakUnits.Cells

namespace WeakUnits.Rewriting.Construction.Representative
open Cells Theta
variable {X : Pre (theta 4)} (U : Representative X)

noncomputable def labels : GlobeLabels U.model X where
  point := U.label₀
  edge := U.label₁
  diagram := U.label₂
  change := U.label₃
  edge_side := U.sides₁
  diagram_side t e := by cases e <;> exact U.sides₂ t _
  change_side t e := by cases e <;> exact U.sides₃ t _
  boundary := U.boundary
  top_side := U.boundary_side
  cell := U.component

theorem covers : U.labels.Covers where
  objects := U.vertices
  edges := U.paths
  diagrams a t h := U.diagrams a t (by intro e; cases e <;> exact h _)
  changes a t h := U.changes a t (by intro e; cases e <;> exact h _)
  cells a :=
    ⟨fun p q h => (U.realize_component a p).symm.trans ((congrArg (U.realize a) h).trans
      (U.realize_component a q)),fun t => ⟨U.realize a t,U.component_realize a t⟩⟩

/-- The construction of the strict operations and the coverage part
of Theorem 1.1. No unitalization property is assumed. -/
theorem strict_representative (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) :
    ∃ A : Four, ∃ L : GlobeLabels A X, L.Covers :=
  ⟨(build f k).model,(build f k).labels,(build f k).covers⟩

end WeakUnits.Rewriting.Construction.Representative
