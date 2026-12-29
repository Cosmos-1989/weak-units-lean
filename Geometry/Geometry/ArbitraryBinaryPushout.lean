module
public import Geometry.PureSiteRigidity

@[expose] public section

/-! # Identifying both legs and the actual region for every binary pushout -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

variable {i : Fin n} {X : Pos (arrows n)} {a b : summit n ⟶ X}
    (h : IsPushout (leg i true) (leg i false) a b)

def comparison (h : IsPushout (leg i true) (leg i false) a b) : X ≅ Inert.shape i :=
  h.isoIsPushout _ _ (pure_square i).toIsPushout

include h in
theorem compare_ports : a ≫ (comparison h).hom = port i 0 ∧
    b ≫ (comparison h).hom = port i 1 :=
  ⟨h.inl_isoIsPushout_hom _ _ (pure_square i).toIsPushout,
    h.inr_isoIsPushout_hom _ _ (pure_square i).toIsPushout⟩

include h in
theorem local_at_pushout (T : PositiveDiagram (arrows n)) (k : Inert.Injective T)
    (s : Right.pureSegal T) : Inert.Local (Inert.actualInclusion (domain X)) T := by
  rw [← preimage_domain (comparison h)]
  exact preimage_local (Inert.regionAt i) _ (Inert.binary_local i T k s)

end Gluing
end
end WeakUnits.Geometry.Sites
