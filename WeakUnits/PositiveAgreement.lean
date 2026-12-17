module
public import WeakUnits.PositiveFibre

@[expose] public section

/-! # The simultaneous comparison on all degrees of every prescribed four-globe fibre -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj}

variable (a : U.D.Frame) {m : Nat}
local notation "G" => disk₄

theorem compatible (s : (U.Fibre a).obj m) (c : U.model.four.X a) :
    (∃ t : (U.bridge.obj G).obj m,
      ((U.left.val G).app t).val = U.D.tile c ∧ (U.right.val G).app t = s.val) ↔
      U.labels.cell a c = (U.Fibre a).quotient.app s := by
  constructor
  · rintro ⟨t,h,b⟩
    have w : U.OnFrame a t := by
      intro e
      rw [h]
      exact U.D.tile_face c e
    obtain ⟨r,rfl⟩ := (U.fibre_exact a t).mp w
    have e : r = s := Subtype.ext ((U.right_into a r).symm.trans b)
    subst r
    have l := U.D.tile_injective a (h.symm.trans (U.left_into a s))
    exact (congrArg (U.component a) l).trans (U.component_realize a _)
  intro h
  refine ⟨(U.into a).app s,(U.left_into a s).trans ?_,U.right_into a s⟩
  exact congrArg (U.D.tile (a := a))
    ((congrArg (U.realize a) h.symm).trans (U.realize_component a c))

theorem agrees₄ (s : (U.Fibre a).obj 0) (c : U.model.four.X a) :
    U.Corresponds (x := G) (U.D.tile c) s.val ↔ U.labels.cell a c = (U.Fibre a).cls s := by
  rw [← (U.Fibre a).quotient_zero]
  exact U.compatible a s c

theorem on_frame (t : (U.bridge.obj G).obj m) (h : U.OnFrame a t) :
    ∃ s : (U.Fibre a).obj m, (U.into a).app s = t ∧
      (∀ r, (U.into a).app r = t → r = s) ∧ (U.right.val G).app t = s.val := by
  obtain ⟨r,rfl⟩ := (U.fibre_exact a t).mp h
  exact ⟨r,rfl,fun _ e => U.into_one a m e,U.right_into a r⟩

end Representative
end WeakUnits.Rewriting.Construction
