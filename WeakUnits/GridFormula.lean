module
public import WeakUnits.DiagramEmbedding

@[expose] public section

/-! # Computing both two-dimensional operations before restricting to selected diagrams -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

variable {i : Fin 4} {a b c : D.Boundary}

theorem row_formula (h : D.paths.layer.Join i a b c) (k : i.val < 1)
    (p : D.planes.vertices.X a) (q : D.planes.vertices.X b) :
    (D.planes.vertices.op h p q).val.val =
    product (C := theta 3) (x := up₁) (K := D.nerve) (spine (S := Support.thetaSystem 3) D.strict) p.val.val q.val.val := by
  have e := D.lines.lower_value (x := (theta 2).pt) (D.paths.face.joint h) k p q
  refine (congrArg Subtype.val e).trans ?_
  have f := D.lines.wall (D.paths.face.joint h) k
  have v := D.bottom.graph (x := up₁) (D.pairs.joint f) p.val q.val
  have l : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k)
  exact v.2 l rfl rfl

noncomputable def forgetEndpoints (b : Pair C) :
    NatMap (D.lines.nerve b) (homs (C := theta 3) D.nerve) :=
  ⟨Subtype.val,fun _ _ => rfl⟩

theorem column_formula (h : D.paths.layer.Join i a b c) (k : i.val = 1)
    (p : D.planes.vertices.X a) (q : D.planes.vertices.X b) :
    (D.planes.vertices.op h p q).val.val =
    product (spine (S := Support.thetaSystem 2)
      (hom_strict (theta_constant 3) D.strict)) (x := (theta 2).pt) p.val.val q.val.val := by
  cases h with
  | low f => exact (Nat.ne_of_lt ((objects C.graph.Obj).next.below f) k).elim
  | @top h a r s t =>
    have e := D.lines.high_eq (x := (theta 2).pt) k (p := D.path r)
      (q := D.path s) (r := D.path t) p q
    refine (congrArg (fun u => u.val.val) e).trans ?_
    have g := Triangle.of_product (x := (theta 2).pt) (a := p.val) (b := q.val)
      (D.lines.spine_at a) (p.property.2.trans q.property.1.symm)
    exact ((g.map (D.forgetEndpoints a)).value _).symm

end Ambient
end WeakUnits.Rewriting.Computad
