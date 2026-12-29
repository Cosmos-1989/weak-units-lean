module
public import Geometry.MathlibPrescribedPrism
public import Geometry.ReindexParameters

@[expose] public section

/-! # Homotopies of ordinary diagrams with both endpoints and the full restricted homotopy fixed -/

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

def forgetParam (T : J ⥤ PositiveDiagram W) (K : SSet.{0}) : tensorDiagram T K ⟶ T where
  app _ := {
    app := fun _ => CartesianMonoidalCategory.fst _ _
    naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

def NaturalPrisms {A B : J ⥤ PositiveDiagram W} (p : A ⟶ B)
    (e : Fin 2 → (B ⟶ T)) (g : tensorDiagram A Δ[1] ⟶ T) (n : ℕ) :=
  {u : tensorDiagram B (Δ[1] ⊗ Δ[n]) ⟶ T //
    (∀ j, external (𝟙 B) (endAt Δ[n] j) ≫ u = forgetParam B Δ[n] ≫ e j) ∧
      external p (𝟙 _) ≫ u = external (𝟙 A) (CartesianMonoidalCategory.fst Δ[1] Δ[n]) ≫ g}

abbrev endpoint (h : EmptyAt (discreteData M)) (e : (Mapping M T) _⦋0⦌) : nerve M ⟶ T :=
  (pureLabels _ h T).symm e

abbrev homotopy (h : EmptyAt (discreteData M)) (g : (Mapping M T) _⦋1⦌) :
    tensorDiagram (nerve M) Δ[1] ⟶ T :=
  representProduct h T Δ[1] (SSet.yonedaEquiv.symm g)

theorem endpoint_formula (h : EmptyAt (discreteData M)) (e : (Mapping M T) _⦋0⦌) :
    representProduct h T K (SSet.const (Y := Mapping M T) e) =
      forgetParam (nerve M) K ≫ endpoint h e := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro s
  rfl

theorem track_formula (h : EmptyAt (discreteData M)) (g : (Mapping M T) _⦋1⦌) (n : ℕ) :
    representProduct h T _ (requested g n) =
      external (𝟙 (nerve M)) (CartesianMonoidalCategory.fst Δ[1] Δ[n]) ≫ homotopy h g :=
  changeParameter _ _ _

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
