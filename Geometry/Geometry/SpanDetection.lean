module
public import Geometry.LiftedDetection

@[expose] public section

/-! # Commuting comparison triangles with a prescribed span of mapping spaces -/

namespace WeakUnits.Geometry.Bisimplicial.SegalFibre
open CategoryTheory Opposite Rezk.Kan
open scoped Simplicial
noncomputable section
variable {K L M : SSet.{1}} {f : K ⟶ L} {g : L ⟶ M}

theorem compose_path {p q : K ⟶ L} (h : Large.Path p q) (r : L ⟶ M) :
    Large.Path (p ≫ r) (q ≫ r) := by
  obtain ⟨A,rfl⟩ := presented_nerve K
  obtain ⟨B,rfl⟩ := presented_nerve L
  obtain ⟨C,rfl⟩ := presented_nerve M
  exact Large.path_post h r

theorem precompose_path {p q : L ⟶ M} (h : Large.Path p q) (r : K ⟶ L) :
    Large.Path (r ≫ p) (r ≫ q) := by
  obtain ⟨A,rfl⟩ := presented_nerve K
  obtain ⟨B,rfl⟩ := presented_nerve L
  obtain ⟨C,rfl⟩ := presented_nerve M
  exact Large.path_pre h r

theorem Detected.across {p : K ⟶ L} {q : K ⟶ M} (d : Detected p) (e : Detected q) :
    ∃ r : L ⟶ M, Detected r ∧ Large.Path q (p ≫ r) := by
  obtain ⟨s,i,h,_⟩ := d.inverse
  have v := compose_path h q
  rw [Category.id_comp,Category.assoc] at v
  exact ⟨s ≫ q, i.comp e, v⟩

theorem Detected.unique {p : K ⟶ L} {q : K ⟶ M} {r s : L ⟶ M} (d : Detected p)
    (h : Large.Path q (p ≫ r)) (k : Large.Path q (p ≫ s)) : Large.Path r s := by
  obtain ⟨A,rfl⟩ := presented_nerve K
  obtain ⟨B,rfl⟩ := presented_nerve L
  obtain ⟨C,rfl⟩ := presented_nerve M
  exact Large.cancel_on_source d.homotopy (.trans _ _ _ (.symm _ _ h) k)

theorem across_components {p : K ⟶ L} {q : K ⟶ M} {r : L ⟶ M}
    (h : Large.Path q (p ≫ r)) (t : SSet.π₀ K) :
    SSet.mapπ₀ r (SSet.mapπ₀ p t) = SSet.mapπ₀ q t :=
  (SSet.mapπ₀_comp_apply p r t).symm.trans (h.components t).symm

end
end WeakUnits.Geometry.Bisimplicial.SegalFibre
