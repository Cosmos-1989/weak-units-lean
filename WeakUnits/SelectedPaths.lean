module
public import WeakUnits.AmbientCells

@[expose] public section

/-! # Closure and product formula for selected one-cells -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

variable {i : Fin 4} {a b c : Pair C}

theorem compatible (h : (objects C.graph.Obj).Join i a b c) :
    a.tgt = b.src ∧ c.src = a.src ∧ c.tgt = b.tgt := by
  cases h with
  | low p => exact False.elim p
  | top _ => exact ⟨rfl,rfl,rfl⟩

noncomputable def positiveJoin (h : (objects C.graph.Obj).Join i a b c)
    (p : Positive a) (q : Positive b) : Positive c :=
  let e := p.dst.trans ((compatible h).1.trans q.src.symm)
  { path := C.join₁ p.path q.path e
    src := (congrArg Incidence.Arrow.src (C.join₁_val _ _ e)).trans
      (p.src.trans (compatible h).2.1.symm)
    dst := (congrArg Incidence.Arrow.dst (C.join₁_val _ _ e)).trans
      (q.dst.trans (compatible h).2.2.symm)
    ne := by
      rw [C.join₁_val]
      exact fun t => p.ne (List.append_eq_nil_iff.mp t).1 }

theorem line_value (h : (objects C.graph.Obj).Join i a b c)
    (p : D.lines.vertices.X a) (q : D.lines.vertices.X b) :
    (D.lines.vertices.op h p q).val =
      product (spine (S := Support.thetaSystem 3) D.strict) (x := (theta 3).pt) p.val q.val := by
  cases h with
  | low f => exact False.elim f
  | top k x y z =>
    exact congrArg Subtype.val
      (D.bottom.high_eq k (p := D.points.val _ x) (q := D.points.val _ y)
        (r := D.points.val _ z) p q)

theorem path_mul (h : (objects C.graph.Obj).Join i a b c)
    (p : Positive a) (q : Positive b) :
    D.path (positiveJoin h p q) = D.lines.vertices.op h (D.path p) (D.path q) := by
  apply Subtype.ext
  rw [D.line_value]
  exact ((C.path_triangle p.path q.path (p.dst.trans ((compatible h).1.trans q.src.symm))).map
    D.include₁).value _ |>.symm

noncomputable def paths : Choice D.lines.vertices where
  X a := Positive (C := C) a
  val _ := D.path
  one _ := D.path_one
  closed h p q := ⟨positiveJoin h p q,D.path_mul h p q⟩

theorem paths_mul (h : (objects C.graph.Obj).Join i a b c)
    (p : Positive a) (q : Positive b) :
    D.paths.layer.op h p q = positiveJoin h p q :=
  D.paths.one _ ((D.paths.value h _ _).trans (D.path_mul h p q).symm)

noncomputable abbrev planes := D.lines.after D.paths

end Ambient
end WeakUnits.Rewriting.Computad
