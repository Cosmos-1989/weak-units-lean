module
public import WeakUnits.RectangularGlobes
public import WeakUnits.SelectedPullback

@[expose] public section

/-! # The rectangular labelling and all of the fibre hypotheses of the recognition lemma -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj}

open Rect

noncomputable def nerve : Theta.Positive.Space (axes 4) :=
  U.D.good₀.rect PUnit.unit

noncomputable def joint := U.bridge.pull (rho 4)
noncomputable def l : Mor U.joint U.nerve := U.left.pull (rho 4)
noncomputable def r : Mor U.joint (Theta.Positive.restrict (axes 4) (X.pull (rho 4).toFun)) :=
  U.right.pull (rho 4)

def labelled (i : (product 4).Obj) (s : U.D.nerve.obj ((rho 4).obj i))
    (t : V X ((rho 4).obj i)) : Prop :=
  ∃ u : (U.joint.obj i).obj 0, ((U.l.val i).app u).val = s ∧ (U.r.val i).app u = t

structure Compared : Prop where
  covers : U.labels.Covers
  left : ∀ i, Pasting.TrivialFibration (U.l.val i)
  objects : ∀ v : U.model.O, U.labelled obj₀ (U.D.include₀.app (x := disk₀) v) (U.labels.point v)
  edges : ∀ {a : Pair U.C} (t : Computad.Ambient.Positive a),
    U.labelled obj₁ (U.D.include₁.app (x := disk₁) t.path) (U.labels.edge t)
  diagrams : ∀ {a : U.D.Boundary} (t : U.D.Diagram a),
    U.labelled obj₂ (U.D.include₂.app (x := disk₂) t.grid) (U.labels.diagram t)
  changes : ∀ {a : U.D.Shell} (t : U.D.changes.X a),
    U.labelled obj₃ (U.D.change t) (U.labels.change t)
  cells : ∀ (a : U.D.Frame) (t : U.model.four.X a) (s : (U.Fibre a).obj 0),
    U.labelled obj₄ (U.D.tile t) s.val ↔ U.labels.cell a t = (U.Fibre a).cls s

theorem compared : U.Compared where
  covers := U.covers
  left := Mor.pull_weak U.weak (rho 4)
  objects := U.agrees₀
  edges := U.agrees₁
  diagrams := U.agrees₂
  changes := U.agrees₃
  cells a t s := U.agrees₄ a s t

/-- The input for recognition is constructed from the target alone.
Recognition by unitalization and completion is a separate statement. -/
theorem comparison (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) : ∃ A : Representative X, A.Compared :=
  ⟨build f k,(build f k).compared⟩

end Representative
end WeakUnits.Rewriting.Construction
