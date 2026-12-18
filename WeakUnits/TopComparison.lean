module
public import WeakUnits.TopRelative

@[expose] public section

/-! # Bijection on top classes for the strict comparison with the full target -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

theorem full₄ : U.D.select₃.Full U.D.good₄ (by decide) U.select₄ U.val₃ U.mem₄ (E₃ X) := by
  intro a x y f l r
  let b : U.D.Frame := ⟨a,x,y⟩
  have side : ∀ e, (X.act ((topRim 3).face e)).app f =
      (X.obj disk₃).constant ((U.boundary b).side e) 0 := by
    intro e
    erw [(X.obj disk₃).constant_zero,U.boundary_side]
    cases e
    · erw [face₄_false]
      exact l.trans (U.change_value x)
    erw [face₄_true]
    exact r.trans (U.change_value y)
  let t : (U.Fibre b).obj 0 := ⟨f,side⟩
  obtain ⟨p,e⟩ := (U.covers.cells b).2 ((U.Fibre b).cls t)
  exact ⟨p,U.rel_of_cls ((U.realizes_vertex b p).trans e)⟩

def cmp₄ : Outer.Comparison (W := site 0) (X := T₃ X) (E₃ X) U.model.four 3 rfl :=
  U.D.select₃.compare U.D.good₄ (by decide) U.select₄ U.val₃ U.mem₄ _ rfl U.full₄

theorem detects₄ : U.cmp₄.Detects U.model.equal4 := by
  intro a s t
  change s = t ↔ _
  constructor
  · rintro rfl
    exact Pasting.Arc.Rel.refl _
  intro h
  apply (U.covers.cells a).1
  exact (U.realizes_vertex a s).symm.trans
    ((U.cls_of_rel (s := (U.sectionMap a).app (m := 0) s) (t := (U.sectionMap a).app (m := 0) t)
      h).trans (U.realizes_vertex a t))
end
end Representative
end WeakUnits.Rewriting.Construction
