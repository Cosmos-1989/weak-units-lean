module
public import Geometry.BinaryRegions

@[expose] public section

/-! # The intrinsic union equals the lower skeleton adjoined to the two input images -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

variable {i : Fin n} {X Y : Pos (arrows n)} {a b : summit n ⟶ X}

theorem canonical (i : Fin n) :
    region (port i 0) (port i 1) = domain (Inert.shape i) := by
  refine Subfunctor.ext (funext fun y => Set.ext fun f => ?_)
  change f ∈ (region (port i 0) (port i 1)).obj (op y.unop) ↔ _
  rw [region_iff]
  constructor
  · rintro (l|⟨u,rfl⟩|⟨u,rfl⟩)
    · exact (membership f).mpr (.inr l)
    · exact (domain _).map u.op (on_inputs i 0)
    · exact (domain _).map u.op (on_inputs i 1)
  intro h
  by_cases l : (Theta.height n).low y.unop.val
  · exact .inl l
  obtain ⟨j,v,t⟩ := only_inputs (Y := y.unop) h l
  have z : j = 0 ∨ j = 1 := by omega
  rcases z with rfl|rfl
  · exact .inr (.inl ⟨v,t⟩)
  exact .inr (.inr ⟨v,t⟩)

theorem region_eq (h : IsPushout (leg i true) (leg i false) a b) :
    region a b = domain X := by
  obtain ⟨x,t⟩ := rigid (comparison h)
  subst X
  obtain ⟨u,v⟩ := compare_ports h
  rw [eq_of_heq t,Category.comp_id] at u v
  rw [u,v,canonical]

end Gluing
end
end WeakUnits.Geometry.Sites
