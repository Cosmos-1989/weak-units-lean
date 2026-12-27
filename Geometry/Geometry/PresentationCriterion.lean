module
public import Geometry.HorizontalDescent
public import Geometry.LocalizationTransport
public import Geometry.StrictLocalizationTests

@[expose] public section

/-! # Agreement of complete Segal and quasicategorical localization tests for any presentation -/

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

theorem presentation_compare (h : MG.Ids D) (b : CSS.Complete A)
    (q : InvertsMarks i) : ∃ p : Hom (CSS.presentation D) A,
      (MG.localize h).comp p = i ∧ (Presents i ↔ Invertible p) := by
  obtain ⟨p,e⟩ := extends_strictly (MG.localizes_arrows h) (MG.localization h b) i q
  refine ⟨p,e,fun a => MG.unique (MG.presents h) a (by rw [e]; exact .refl _),?_⟩
  intro u
  subst i
  refine ⟨b,q,fun {Z} d => ?_⟩
  exact ((u.before Z).zero.comp ((MG.presents h).universal d))

theorem raw_inverts_iff (b : CSS.Complete A) :
    InvertsMarks i ↔ Inverts (marks D) (horizontalMap i) :=
  forall_congr' fun x => imp_congr_right fun _ =>
    Bisimplicial.Underlying.weak_iff b (Joyal.edgeOf (X := horizontal A) (i.app x))

theorem via_iso (h : MG.Ids D) (b : CSS.Complete A) (e : X ≅ horizontal (ordinary D))
    (q : InvertsMarks i) : Presents i ↔
      IsLocalization (fun x => marks D (e.hom.app _ x)) (e.hom ≫ horizontalMap i) := by
  let _ := Bisimplicial.Underlying.underlying b
  obtain ⟨p,v,r⟩ := presentation_compare h b q
  have l := ((completion_test h).preIso e).localization.post_iff (horizontalMap p)
  have k : (e.hom ≫ horizontalMap (MG.localize h)) ≫ horizontalMap p =
      e.hom ≫ horizontalMap i := by
    rw [Category.assoc,← v]
    rfl
  rw [k] at l
  exact r.trans ((invertible_iff (CSS.isComplete D) b p).trans l.symm)

theorem presents_iff (h : MG.Ids D) (b : CSS.Complete A) :
    Presents i ↔ IsLocalization (marks D) (horizontalMap i) := by
  have v (q : InvertsMarks i) : Presents i ↔ IsLocalization (marks D) (horizontalMap i) := by
    have l := via_iso h b (Iso.refl _) q
    rw [Iso.refl_hom,Category.id_comp] at l
    exact l
  exact ⟨fun p => (v p.arrows).mp p,fun p => (v ((raw_inverts_iff b).mpr p.arrows)).mpr p⟩

end
end WeakUnits.Geometry.Rectangular
