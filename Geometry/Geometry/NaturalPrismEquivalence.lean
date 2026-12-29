module
public import Geometry.NaturalPrismData

@[expose] public section

/-! # Every simplex of a relative natural path space on the original positive site -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T U : J ⥤ PositiveDiagram W} {K L : SSet.{0}}
open SSet MonoidalCategory Joyal.Prism
variable {X Y : Pasting.Simp} {n : ℕ}
variable (hm : EmptyAt (discreteData M)) (hn : EmptyAt (discreteData N))
    (p : SourceMap M N) (e : Fin 2 → (Mapping N T) _⦋0⦌) (g : (Mapping M T) _⦋1⦌)

def prismEquiv (n : ℕ) : Prisms (restrictTo p T) e g n ≃
    NaturalPrisms (along p) (fun j => endpoint hn (e j)) (homotopy hm g) n := by
  refine Equiv.subtypeEquiv (representProduct hn T (Δ[1] ⊗ Δ[n])) ?_
  intro u
  apply and_congr
  · apply forall_congr'
    intro i
    rw [← (representProduct hn T Δ[n]).injective.eq_iff,changeParameter,endpoint_formula]
  rw [← (representProduct hm T (Δ[1] ⊗ Δ[n])).injective.eq_iff,changeSource hm hn,track_formula]

abbrev strict (p : SourceMap M N) (T : J ⥤ PositiveDiagram W)
    (e : Fin 2 → (Mapping N T) _⦋0⦌) (g : (Mapping M T) _⦋1⦌) :=
  Theta.Indexed.Extensions (Theta.Indexed.project p (extend T)) e g

def identify (n : ℕ) :
    (strict p T e g).obj n ≃
      NaturalPrisms (along p) (fun j => endpoint hn (e j)) (homotopy hm g) n :=
  (decodePrism (Theta.Indexed.project p (extend T)) e g n).trans (prismEquiv hm hn p e g n)

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
