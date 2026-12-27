module
public import WeakUnits.PinnedMapping

@[expose] public section

/-! # A Segal deformation stationary on the distinguished degenerate edge -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

abbrev first (m : Nat) := rowMap (Repeat.cross (m := m) 0)

def spineEdge (m) : Hom (row 1) (spine (m+1)).obj where
  app x := ⟨x.comp (Repeat.cross 0),fun j l => by
    simp only [Delta.comp,Repeat.cross]
    omega⟩
  nat _ _ _ := rfl

theorem strict_at {x : (MapSpace (row (m+1)) Z).pt () k}
    (h : (maps (first m) Z).has x) :
    StrictAt 0 ((evaluateRow Z (m+1)).app x) := by
  let e := (restrict (first m) Z).app x
  have w : (restrict (rowMap stop) Z).app e = e := h
  refine ⟨(act Z (Delta.point 0)).app ((evaluateRow Z 1).app e),?_⟩
  refine (app_eq (eval_act Z (Repeat.cross 0)) x).symm.trans ?_
  refine (congrArg (evaluateRow Z 1).app w.symm).trans ?_
  exact (app_eq (eval_act Z stop) e).trans
    (Rows.act_comp Z (Delta.drop 1) (Delta.point 0) _).symm

theorem strict_dup (m) (Z : Space.{1} 1) :
    Lands (maps (first m) Z) (restrict (rowMap (dup 0)) Z) := by
  intro p k x
  have e : (rowMap stop).comp ((first m).comp (rowMap (dup 0))) =
      (first m).comp (rowMap (dup 0)) := by
    apply Hom.ext
    intro p k t
    change (t.comp stop).comp ((Repeat.cross 0).comp (dup 0)) = t.comp ((Repeat.cross 0).comp (dup 0))
    rw [dup_cross]
    rfl
  exact app_eq (congrArg (fun a => restrict a Z) e) x

def double (m) (Z : Space.{1} 1) := land _ (strict_dup m Z)

theorem collapse {T : Space.{1} 0} (m : Nat) (d : CSS.Complete Z)
    (a : Hom T (maps (first m) Z).obj) :
    ∃ b : Hom T (MapSpace (row m) Z), Homotopic a (b.comp (double m Z)) := by
  let v := a.comp (incl (maps (first m) Z))
  let f := v.comp (evaluateRow Z (m+1))
  have j {k} (x : T.pt () k) : StrictAt 0 (f.app x) := strict_at (a.app x).property
  obtain ⟨b,e⟩ := lift_spine d (descend 0 f j)
  let g := b.comp (element Z m)
  have r : (g.comp (restrict (rowMap (dup 0)) Z)).comp (restrict (incl (spine (m+1))) Z) =
      v.comp (restrict (incl (spine (m+1))) Z) := by
    have t := (as_spine (b.comp (act Z (dup 0)))).symm.trans
      ((congrArg enclose (match_spine 0 f j b e)).trans (as_spine f))
    have l : (b.comp (act Z (dup 0))).comp (element Z (m+1)) =
        g.comp (restrict (rowMap (dup 0)) Z) := congrArg (Hom.comp b) (act_element Z _)
    have u : f.comp (element Z (m+1)) = v := congrArg (Hom.comp v) (elem_id _ _)
    rw [l,u] at t
    exact t
  obtain ⟨w,p,q⟩ := homotopy (((CSS.tests Z).mp d).2.1 (m+1)).lifts
    v (g.comp (restrict (rowMap (dup 0)) Z)) (fun x => app_eq r.symm x)
  have l : Lands (maps (first m) Z) w := fun x =>
    (congrArg (fun y => (maps (spineEdge m) Z).has y) (q x)).mpr (a.app x.2).property
  exact ⟨g,.of_edge (land w l) (Hom.ext fun x => Subtype.ext (p 0 x))
    (Hom.ext fun x => Subtype.ext (p 1 x))⟩

end Pin

end MG

end
end WeakUnits.Rezk.Kan
