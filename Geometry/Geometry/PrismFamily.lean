module
public import Geometry.Ordered

@[expose] public section

/-! # Values of a compatible family depend only on the two marginals -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Prism
variable {l m n k : ℕ}

variable {a : ⦋m⦌ ⟶ ⦋n⦌} {t : ⦋m⦌ ⟶ ⦋1⦌}
    {b : ⦋k⦌ ⟶ ⦋n⦌} {u : ⦋k⦌ ⟶ ⦋1⦌}

/-- Choose a representative for each grid value. The choice is constant
across any run of equal values and order-preserving on the image. -/
theorem reindex (e : ∀ x, grid a t x ∈ Set.range (grid b u)) :
    ∃ v : ⦋m⦌ ⟶ ⦋k⦌, v ≫ b = a ∧ v ≫ u = t ∧
      (v : Fin (m+1) → Fin (k+1)) = Function.invFun (grid b u) ∘ grid a t := by
  let f := Function.invFun (grid b u) ∘ grid a t
  have g (i : Fin (m+1)) : grid b u (f i) = grid a t i := Function.invFun_eq (e i)
  have h : Monotone f := by
    intro x y xy
    rcases le_total (f x) (f y) with l|l
    · exact l
    have d := mono_grid b u l
    rw [g,g] at d
    exact le_of_eq (congrArg (Function.invFun (grid b u)) (le_antisymm (mono_grid a t xy) d))
  refine ⟨SimplexCategory.Hom.mk ⟨f,h⟩,?_,?_,rfl⟩
  · ext i
    exact congrArg Fin.val (congrArg Prod.fst (g i))
  ext i
  exact congrArg Fin.val (congrArg Prod.snd (g i))

variable {B : Type*} [TopologicalSpace B]

structure Family (n : ℕ) (B : Type*) [TopologicalSpace B] where
  val : ∀ {m : ℕ}, (⦋m⦌ ⟶ ⦋n⦌) → (⦋m⦌ ⟶ ⦋1⦌) → C(Point m,B)
  natural : ∀ {m k : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (t : ⦋m⦌ ⟶ ⦋1⦌)
      (v : ⦋k⦌ ⟶ ⦋m⦌) (w : Point k),
      val (v ≫ a) (v ≫ t) w = val a t (StdSimplex.map v w)

variable (E : Family n B)

theorem factor (e : ∀ x, grid a t x ∈ Set.range (grid b u)) (z : Point m) :
    E.val a t z = E.val b u (StdSimplex.map (Function.invFun (grid b u)) (joint a t z)) := by
  obtain ⟨v,r,s,d⟩ := reindex e
  unfold joint
  rw [← StdSimplex.map_comp,← d,← E.natural,r,s]

theorem same {z : Point m} {w : Point k}
    (h : StdSimplex.map a z = StdSimplex.map b w) (g : StdSimplex.map t z = StdSimplex.map u w) :
    E.val a t z = E.val b u w := by
  obtain ⟨l,v,c,rfl,pos⟩ := supported z
  have eq : joint (v ≫ a) (v ≫ t) c = joint b u w :=
    (StdSimplex.map_comp c v (grid a t)).trans (joint_eq h g)
  have sub (x : Fin (l+1)) : grid (v ≫ a) (v ≫ t) x ∈ Set.range (grid b u) := by
    have ne : (joint a t (StdSimplex.map v c)).weights (grid a t (v x)) ≠ 0 :=
      positive (grid a t) _ (pos x)
    rw [joint_eq h g] at ne
    exact Classical.byContradiction fun d =>
      ne ((StdSimplex.mem_range_map_iff (grid b u) _).mp ⟨w,rfl⟩ _ d)
  rw [← E.natural,factor E sub,eq]
  exact (factor E (a := b) (t := u) (fun x => Set.mem_range_self x) w).symm

end Prism

end
end WeakUnits.Geometry
