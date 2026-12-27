module
public import Geometry.SubspaceDetection

@[expose] public section

/-! # Simplicial subobjects realize to closed subspaces -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace SupportChart
variable {l k : ℕ} {U : Pasting.Sub X}

theorem closed_on_charts (D : Set (space X)) :
    IsClosed D ↔ ∀ ⦃n⦄ (s : X.obj n), IsClosed (atSimplex X s ⁻¹' D) := by
  refine ⟨fun h _ s => h.preimage (atSimplex X s).continuous,fun h => ?_⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_continuous_mem.mpr
  apply (continuous_iff_simplex (B := TopCat.of Prop) _).mpr
  intro n s
  exact isOpen_iff_continuous_mem.mp (h s).isOpen_compl

def Pieces (U : Pasting.Sub X) (s : X.obj n) :=
  {a : ⦋n⦌ ⟶ ⦋n⦌ // U.has (face s a)}

instance (U : Pasting.Sub X) (s : X.obj n) : Finite (Pieces U s) :=
  inferInstanceAs (Finite {a : ⦋n⦌ ⟶ ⦋n⦌ // U.has (face s a)})

theorem chart (s : X.obj n) (D : Set (space U.toSimp)) :
    atSimplex X s ⁻¹' (realize U.incl '' D) =
    ⋃ a : Pieces U s, {p | Fixes a.val p} ∩ (atSimplex U.toSimp (part _ a.property) ⁻¹' D) := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨a,h,d,rfl⟩ := normalize ((image_iff _ _ _).mp e)
    exact ⟨⟨a,h⟩,d,hz⟩
  rintro ⟨a,h,v⟩
  exact ⟨_,v,ambient ⟨n,a.val,p,a.property,fixes_point h,rfl⟩⟩

theorem closed (U : Pasting.Sub X) : IsClosedMap (realize U.incl) := by
  intro D h
  apply (closed_on_charts _).mpr
  intro n s
  rw [chart]
  apply isClosed_iUnion_of_finite
  intro a
  exact (closed_fixes a.val).inter (h.preimage (atSimplex _ _).continuous)

/-- No dimension bound, Kan hypothesis, or local finiteness assumption. -/
theorem embedding (U : Pasting.Sub X) : Topology.IsClosedEmbedding (realize U.incl) :=
  .of_continuous_injective_isClosedMap (realize U.incl).hom.continuous
    (injective U) (closed U)

def homeomorphism (U : Pasting.Sub X) :
    space U.toSimp ≃ₜ Set.range (realize U.incl) :=
  (embedding U).isEmbedding.toHomeomorph

theorem membership (s : X.obj n) (p : Point n) (U : Pasting.Sub X) :
    atSimplex X s p ∈ Set.range (realize U.incl) ↔
      ∃ (a : ⦋n⦌ ⟶ ⦋n⦌), Fixes a p ∧ U.has (face s a) := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨a,e,g,_⟩ := normalize ((image_iff _ _ _).mp h)
    exact ⟨a,g,e⟩
  rintro ⟨a,h,g⟩
  exact ⟨_,ambient ⟨n,a,p,g,fixes_point h,rfl⟩⟩

end SupportChart

end
end WeakUnits.Geometry
