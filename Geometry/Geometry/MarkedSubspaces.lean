module
public import Geometry.SaturatedComponents
public import Geometry.HomComponentCriterion

@[expose] public section

/-! # Topological marked mapping spaces selected by continuous evaluations -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

namespace MarkedSpace
open Disks (globes rectMarks rectDerived)
variable {C : Theta.Cat} {W : Wide C} {B : Collapses C} {P : Positive.Space W}
    {n : ℕ}

variable (A : Marking B P) (T : Pre C)

/-- A marked generator must land in a path component met by the
prescribed degeneracy. The test is on points of the whole realization. -/
def marked : Set (space (Ran.derived P (restrict W T))) :=
  {z | ∀ i v, A.has i v → realize (Ran.evaluate P (restrict W T) (B.upper i) v) z ∈
    reached (T.act (B.arrow i))}

def strict : Set (space (P.maps (restrict W T))) :=
  {z | ∀ i v, A.has i v → realize (Marking.eval (B := B) (P := P) T i v) z ∈
    reached (T.act (B.arrow i))}

theorem coherent_image :
    Set.range (realize (A.coherent T).incl) = marked A T := by
  ext z
  obtain ⟨d,s,p,rfl⟩ := simplex_surjective z
  rw [simplex_iff (A.coherent_closed T)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro _
  rw [atSimplex_map]
  exact (saturated_simplex (T.act (B.arrow i))
    ((Ran.evaluate P (restrict W T) (B.upper i) v).app s) p).symm

theorem strict_image :
    Set.range (realize (A.valid T).incl) = strict A T := by
  ext z
  obtain ⟨d,s,p,rfl⟩ := simplex_surjective z
  have k : Pasting.ComponentsOf.Closed (A.valid T) := fun h => A.components h
  rw [simplex_iff k]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro _
  rw [atSimplex_map,saturated_simplex]

def chart : space (A.coherent T).toSimp ≃ₜ marked A T :=
  SupportChart.identify _ (coherent_image A T)

def strictChart : space (A.valid T).toSimp ≃ₜ strict A T :=
  SupportChart.identify _ (strict_image A T)

theorem marked_clopen : IsClopen (marked A T) := by
  rw [← coherent_image]
  exact clopen (A.coherent_closed T)

theorem strict_clopen : IsClopen (strict A T) := by
  rw [← strict_image]
  exact clopen (fun e => A.components e)

end MarkedSpace
end
end WeakUnits.Geometry
