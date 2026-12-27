module
public import Geometry.HorizontalTesting
public import Geometry.QuasiLocalizationCriterion
public import WeakUnits.LocalizationFactorization

@[expose] public section

/-! # Maps of ordinary nerves and the edge condition on the horizontal row -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

open Rezk.Kan.Embedding (diagonal along front includeRow place sample takeRow flatten sheet spread)
open Bisimplicial.Ho (horizontal horizontalMap)
open SimplicialHo (interval atBit Related Inverses Categorical Pair)
variable {A B C : Space.{1} 1} {X Y Z : SSet.{1}} {K L : Space.{1} 0}

open Ordinary (Relative)
open Joyal.Marked (Inverts ExtensionTest IsLocalization)
open MG (Presents ordinary marks InvertsMarks)
variable {D : Relative.{1,0}} {i : Hom (ordinary D) A}

def forgetLift (D : Relative.{1,0}) : diag (ordinary D) ⟶ horizontal (ordinary D) where
  app _ := ↾fun z => z.down
  naturality _ _ _ := rfl

def ordinaryIso (D : Relative.{1,0}) : horizontal (ordinary D) ≅ diag (ordinary D) where
  hom := embed _
  inv := forgetLift D
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem ordinary_respects (f : horizontal (ordinary D) ⟶ X) :
    Respects (forgetLift D ≫ f) := by
  intro z
  have e : (forgetLift D).app _ (vertical z) = (horizontal (ordinary D)).σ 0 z := by
    have a : delta (SimplexCategory.σ (0 : Fin 1)) = Delta.drop 1 :=
      Delta.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
    change MG.Chain.pull z (Delta.drop 1) = MG.Chain.pull z (delta (SimplexCategory.σ (0 : Fin 1)))
    rw [a]
  change IsoEdge (X := X) (f.app _ ((forgetLift D).app _ (vertical z)))
  rw [e]
  exact (isoEdge_id (X := horizontal (ordinary D)) z).map _

def onOrdinary (f : horizontal (ordinary D) ⟶ X) : Hom (ordinary D) (nerve X) :=
  write _ (ordinary_respects f)

theorem tested_ordinary (f : horizontal (ordinary D) ⟶ X) : tested (onOrdinary f) = f := by
  rw [tested,onOrdinary,read_write,← Category.assoc]
  exact Category.id_comp f

theorem tested_inj {a b : Hom (ordinary D) (nerve X)} (e : tested a = tested b) : a = b :=
  read_injective ((cancel_epi (ordinaryIso D).hom).mp e)

theorem tested_at (a : Hom A (nerve X)) (x : A.pt (1,()) 0) :
    (tested a).app (op ⦋1⦌) x = (a.app x).app (Delta.ident 1) (Delta.drop 1) :=
  grid_value a x (Delta.ident 1) (Delta.drop 1)

theorem marks_iff [X.Quasicategory] (a : Hom (ordinary D) (nerve X)) :
    InvertsMarks a ↔ Inverts (X := horizontal (ordinary D)) (marks D) (tested a) := by
  unfold InvertsMarks Inverts
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  erw [tested_at]
  exact weak_iff _

end
end WeakUnits.Geometry.Rectangular
