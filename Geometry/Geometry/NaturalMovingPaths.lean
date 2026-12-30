module
public import Geometry.DiagramHomotopyExtension
public import Geometry.MovingEdgeEquivalence

@[expose] public section

/-! # Families of paths with fixed natural endpoints and arbitrary simplicial parameters -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W} {K L : SSet.{0}}
open SSet MonoidalCategory Joyal.Prism
def Paths {D : J ⥤ PositiveDiagram W} (e : Fin 2 → (D ⟶ T)) (K : SSet.{0}) :=
  {u : tensorDiagram D (Δ[1] ⊗ K) ⟶ T //
    ∀ j, external (𝟙 D) (endAt K j) ≫ u = forgetParam D K ≫ e j}

def decode (h : EmptyAt (discreteData M)) (e : Fin 2 → (Theta.Indexed.maps M (extend T)).obj 0) (K : SSet.{0}) :
    (K ⟶ diagram (Theta.Indexed.Parameters.fixed e)) ≃ Paths (fun j => endpoint h (e j)) K := by
  refine (Prescribed.families e K).trans (Equiv.subtypeEquiv (representProduct h T _) ?_)
  intro u
  apply forall_congr'
  intro j
  rw [← (representProduct h T K).injective.eq_iff,changeParameter]
  have a := endpoint_formula (K := K) (T := T) h (e j)
  exact ⟨fun l => l.trans a,fun l => l.trans a.symm⟩

theorem decode_param (h : EmptyAt (discreteData M)) (e : Fin 2 → (Theta.Indexed.maps M (extend T)).obj 0)
    (p : K ⟶ diagram (Theta.Indexed.Parameters.fixed e)) (i : L ⟶ K) :
    (decode h e L (i ≫ p)).val =
      external (𝟙 (nerve M)) (Δ[1] ◁ i) ≫ (decode h e K p).val := rfl

theorem decode_along (h : EmptyAt (discreteData M)) (k : EmptyAt (discreteData N))
    (i : SourceMap M N) (e : Fin 2 → (Theta.Indexed.maps N (extend T)).obj 0) (p : K ⟶ diagram (Theta.Indexed.Parameters.fixed e)) :
    (decode h (fun j => (restrictTo i T).app (op ⦋0⦌) (e j)) K
      (p ≫ arrow (pushPath (Theta.Indexed.project i (extend T)) e))).val =
      external (along i) (𝟙 _) ≫ (decode k e K p).val := rfl

end
end WeakUnits.Geometry.Sites.Diagrams.Families
