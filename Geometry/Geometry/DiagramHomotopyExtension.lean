module
public import Geometry.DiagramEndpointTimes
public import Geometry.DiagramPrismFilling

@[expose] public section

/-! # Strict natural homotopy extension stated entirely in Mathlib diagrams -/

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

open Pasting.Arc (atEnd)

/-- The endpoints, restriction and all solution parameters live on the
unaugmented category of positive shapes. -/
def Extends {A B : J ⥤ PositiveDiagram W} (v : A ⟶ B) (b : Fin 2 → (B ⟶ T)) : Prop :=
  ∀ w : tensorDiagram A Δ[1] ⟶ T, (∀ j, v ≫ b j = insertTime A j ≫ w) →
    (∃ u : tensorDiagram B Δ[1] ⟶ T, (∀ j, insertTime B j ≫ u = b j) ∧
      external v (𝟙 Δ[1]) ≫ u = w) ∧
    Fills (extensionSpace v b w) ∧ ContractibleSpace (toTop.obj (extensionSpace v b w))

include hm in
theorem realize (s : PathRestriction.Solves (Theta.Indexed.project p (extend T)) e) :
    Extends (along p) (fun j => endpoint hn (e j)) := by
  intro w r
  obtain ⟨g,rfl⟩ := (tracks hm T).surjective w
  have k (j) : (Theta.Indexed.project p (extend T)).app (e j) = atEnd g j := by
    apply (pureLabels _ hm T).symm.injective
    exact (along_end hm hn p e j).symm.trans ((r j).trans (time hm g j))
  obtain ⟨⟨q,t,u⟩,a,_⟩ := s.2 g k
  refine ⟨⟨homotopy hn q,?_,?_⟩,fills_of_iso _ (identifyIso hm hn p e g) a,
    contractible hm hn p e g (acyclic_space a)⟩
  · intro j
    exact (time hn q j).trans (congrArg (endpoint hn (T := T)) (t j))
  exact (along_edge hm hn p q).trans (congrArg (homotopy hm (T := T)) u)

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
