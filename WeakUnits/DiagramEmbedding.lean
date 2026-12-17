module
public import WeakUnits.BasedDiagrams

@[expose] public section

/-! # Hom coordinates of a selected two-cell -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

variable {a : D.Boundary}

noncomputable abbrev asArrow (p : D.Diagram a) : (homs (C := theta 3) D.nerve).obj up₁ :=
  D.include₂.app (x := disk₂) p.grid

theorem front (p : D.Diagram a) :
    (homs (C := theta 3) D.nerve).res (Strings.source (theta 2).pt) (D.asArrow p) =
      (D.path (D.left a)).val := by
  change D.nerve.res (up (C := theta 3) (Strings.source (theta 2).pt))
    (D.include₂.app (x := disk₂) p.grid) = D.include₁.app (x := disk₁) (D.left a).path
  erw [← face₂_false,← D.include₂.natural,C.diagram_side,p.front]
  rfl

theorem back (p : D.Diagram a) :
    (homs (C := theta 3) D.nerve).res (Strings.target (theta 2).pt) (D.asArrow p) =
      (D.path (D.right a)).val := by
  change D.nerve.res (up (C := theta 3) (Strings.target (theta 2).pt))
    (D.include₂.app (x := disk₂) p.grid) = D.include₁.app (x := disk₁) (D.right a).path
  erw [← face₂_true,← D.include₂.natural,C.diagram_side,p.back]
  rfl

noncomputable def grid (p : D.Diagram a) : D.planes.vertices.X a :=
  let f := Strings.source (theta 2).pt
  let u := D.asArrow p
  let b := D.path (D.left a)
  ⟨⟨u,(src_res f u).symm.trans ((congrArg (Strings.src (C := theta 3) D.nerve)
        (D.front p)).trans b.property.1),
      (dst_res f u).symm.trans ((congrArg (Strings.dst (C := theta 3) D.nerve)
        (D.front p)).trans b.property.2)⟩,
    Subtype.ext (D.front p),Subtype.ext (D.back p)⟩

theorem grid_one : Function.Injective (D.grid (a := a)) := by
  intro p q h
  have g : D.include₂.app (x := disk₂) p.grid = D.include₂.app (x := disk₂) q.grid :=
    congrArg (fun v => v.val.val) h
  exact Diagram.ext (C.third.mono_inc (D.inj low₂ g))

end Ambient
end WeakUnits.Rewriting.Computad
