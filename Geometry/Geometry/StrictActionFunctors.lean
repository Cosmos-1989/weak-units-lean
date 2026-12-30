module
public import Geometry.FullNaturalTheorem
public import Geometry.PureRelativeTheorem

@[expose] public section

/-! # Small diagrams of free sources and projections as ordinary Mathlib functors -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source StrictAction Projection Sides View Preserves₁ Preserves₂ Preserves₃)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Categories (Base)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {D E : J → Four.{0}}
abbrev Raw := Categories.Object StrictMap.category

def forget : Base Algebraic.source ⥤ Raw where
  obj A := ⟨A.val.val⟩
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def diagram (M : StrictAction (J := Index J) D) : J ⥤ Raw where
  obj a := ⟨D a⟩
  map f := M.res f
  map_id a := M.one a
  map_comp f g := M.mul g f

def parse (M : J ⥤ Raw) :
    StrictAction (J := Index J) (fun a => (M.obj a).val) where
  res f := M.map f
  one a := M.map_id a
  mul f g := M.map_comp g f

theorem parse_diagram (M : StrictAction (J := Index J) D) : parse (diagram M) = M := rfl

theorem diagram_parse (F : J ⥤ Raw) : diagram (J := J) (parse F) = F := rfl

def projections (M : StrictAction (J := Index J) D) (N : StrictAction (J := Index J) E) :
    (diagram M ⟶ diagram N) ≃ Projection M N where
  toFun f := ⟨f.app,fun i => f.naturality i⟩
  invFun p := { app := p.val, naturality := fun _ _ f => p.natural f }
  left_inv _ := rfl
  right_inv _ := rfl

def side (A : J ⥤ Base Algebraic.source) :=
  (Algebraic.recDiagram (sourceData A)).strict

theorem as_diagram (A : J ⥤ Base Algebraic.source) : diagram (J := J) (side A) = A ⋙ forget := rfl

end
end WeakUnits.Geometry.Sites.Diagrams.Free
