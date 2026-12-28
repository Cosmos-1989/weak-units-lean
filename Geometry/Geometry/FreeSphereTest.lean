module
public import Geometry.StandardSphere

@[expose] public section

/-! # A sphere test for zero types among Kan complexes -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

def Null (f : K ⟶ L) : Prop :=
  ∃ y : L _⦋0⦌, Large.Path f (SSet.const y)

theorem null_iff (f : K ⟶ L) : Null f ↔ Pasting.FreelyNull (extract f) := by
  unfold Null Pasting.FreelyNull
  exact exists_congr fun y => path_iff

theorem Null.pre {f : K ⟶ L} (h : Null f) (u : M ⟶ K) : Null (u ≫ f) := by
  obtain ⟨y,t⟩ := (null_iff f).mp h
  exact (null_iff _).mpr ⟨y,t.pre (extract u)⟩

theorem null_source {f : K ⟶ L} (e : M ≅ K) : Null f ↔ Null (e.hom ≫ f) := by
  refine ⟨fun t => t.pre _,fun t => ?_⟩
  simpa only [Iso.inv_hom_id_assoc] using t.pre e.inv

/-- Only spheres of positive dimension enter this test. No bound on their
dimension is imposed, and the constant vertex can depend on the map. -/
def Spherical (K : SSet.{0}) : Prop :=
  ∀ n : ℕ, ∀ f : (∂Δ[n+2] : SSet.{0}) ⟶ K, Null f

theorem spherical_iff (K : SSet.{0}) :
    Spherical K ↔ Pasting.SphericalZero (fromSet K) := by
  constructor
  · intro h n f
    let g := targetEquiv _ K f
    have s : Null g := (null_source (sphere _)).mpr (h n _)
    have a := (null_iff g).mp s
    change Pasting.FreelyNull ((targetEquiv _ K).symm ((targetEquiv _ K) f)) at a
    exact ((targetEquiv _ K).symm_apply_apply f) ▸ a
  intro h n f
  apply (null_source (sphere _).symm).mpr
  exact (null_iff _).mpr (h n _)

theorem zero_spheres (k : KanComplex K) : ZeroType K ↔ Spherical K :=
  (zero_iff _).trans ((Pasting.truncated_iff_spheres (kan_iff.mp k)).trans
    (spherical_iff K).symm)

end
end WeakUnits.Geometry.Small
