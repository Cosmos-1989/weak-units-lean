module
public import Geometry.PlainHomotopies

@[expose] public section

/-! # Fixed-endpoint families of actual transformations and both restriction equations -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

def Paths {D T : PositiveDiagram W} (e : Fin 2 → (D ⟶ T)) (K : SSet.{0}) :=
  {u : tensorValue D (Δ[1] ⊗ K) ⟶ T //
    ∀ j, paramMap (𝟙 D) (endAt K j) ≫ u = proj D K ≫ e j}

def decode (h : Concrete.NoExtra A) (e : Fin 2 → (Site.space A R).obj 0) (K : SSet.{0}) :
    (K ⟶ diagram (Theta.Indexed.Parameters.fixed e)) ≃ Paths (fun j => vertices h R (e j)) K := by
  refine (families e K).trans (Equiv.subtypeEquiv (display h R _) ?_)
  intro u
  apply forall_congr'
  intro j
  rw [← (display h R K).injective.eq_iff,change,constant]

theorem decode_param (h : Concrete.NoExtra A) (e : Fin 2 → (Site.space A R).obj 0)
    (p : K ⟶ diagram (Theta.Indexed.Parameters.fixed e)) (i : L ⟶ K) :
    (decode h e L (i ≫ p)).val =
      paramMap (𝟙 (domain A)) (Δ[1] ◁ i) ≫ (decode h e K p).val := rfl

theorem decode_along (h : Concrete.NoExtra A) (k : Concrete.NoExtra B) (i : Below A B)
    (e : Fin 2 → (Site.space B R).obj 0) (p : K ⟶ diagram (Theta.Indexed.Parameters.fixed e)) :
    (decode h (fun j => (select R i).app (e j)) K
      (p ≫ arrow (pushPath (select R i) e))).val =
      paramMap (includePart i) (𝟙 _) ≫ (decode k e K p).val :=
  rfl

end Prescribed
end
end WeakUnits.Geometry.Sites
