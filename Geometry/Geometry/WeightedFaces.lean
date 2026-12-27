module
public import Geometry.SimplexCover
public import Geometry.Margins
public import WeakUnits.PartialParameter

@[expose] public section

/-! # Faces determined by positive barycentric coordinates -/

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

/-- A monotone partial inverse on the image, extended to the entire ordinal. -/
theorem inverse (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ∃ r : ⦋n⦌ ⟶ ⦋m⦌, ∀ i, f (r (f i)) = f i := by
  classical
  let s (j : Fin (n+1)) := Finset.univ.filter (fun i => f i ≤ j)
  let r : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    (show Fin (n+1) →o Fin (m+1) from {
      toFun := fun j => (s j).sup id
      monotone' := by
        intro i j e
        apply Finset.sup_le
        intro a h
        exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,((Finset.mem_filter.mp h).2).trans e⟩)
    })
  refine ⟨r,fun i => ?_⟩
  have h : i ∈ s (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
  apply le_antisymm
  · obtain ⟨a,u,eq⟩ := Finset.sup_mem_of_nonempty (f := id) (show (s (f i)).Nonempty from ⟨i,h⟩)
    have e : a = r (f i) := eq
    rw [← e]
    exact (Finset.mem_filter.mp u).2
  exact f.toOrderHom.monotone (Finset.le_sup (f := id) h)

def Fixes (a : ⦋n⦌ ⟶ ⦋n⦌) (p : Point n) : Prop :=
  ∀ i, p.weights i ≠ 0 → a i = i

theorem fixes_image {f : ⦋m⦌ ⟶ ⦋n⦌} {r : ⦋n⦌ ⟶ ⦋m⦌}
    (e : ∀ i, f (r (f i)) = f i) (p : Point m) :
    Fixes (r ≫ f) (StdSimplex.map f p) := by
  intro i h
  have hi : i ∈ Set.range f := by
    by_contra g
    exact h ((StdSimplex.mem_range_map_iff f _).mp ⟨p,rfl⟩ _ g)
  obtain ⟨j,rfl⟩ := hi
  exact e j

theorem fixes_face {a : ⦋n⦌ ⟶ ⦋n⦌} {p : Point n} (h : Fixes a p)
    {f : ⦋m⦌ ⟶ ⦋n⦌} (e : ∀ i, p.weights (f i) ≠ 0) : f ≫ a = f := by
  ext i
  exact congrArg Fin.val (h _ (e i))

theorem fixes_point {a : ⦋n⦌ ⟶ ⦋n⦌} {p : Point n} (h : Fixes a p) :
    StdSimplex.map a p = p := by
  obtain ⟨m,f,z,e,hf⟩ := supported p
  calc
    _ = StdSimplex.map (f ≫ a) z := by
      rw [← e]
      exact (StdSimplex.map_comp z f a).symm
    _ = p := by rw [fixes_face h hf,e]

theorem closed_fixes (a : ⦋n⦌ ⟶ ⦋n⦌) : IsClosed {p | Fixes a p} := by
  have eq : {p | Fixes a p} =
      ⋂ i : {j // a j ≠ j}, {p | (p : Point n).weights i.val = 0} := by
    ext p
    rw [Set.mem_iInter]
    exact ⟨fun h i => not_ne_iff.mp (fun g => i.property (h i.val g)),
      fun h i hi => Classical.byContradiction (fun g => hi (h ⟨i,g⟩))⟩
  rw [eq]
  apply isClosed_iInter
  intro i
  exact isClosed_eq (by fun_prop) continuous_const

end SupportChart

end
end WeakUnits.Geometry
