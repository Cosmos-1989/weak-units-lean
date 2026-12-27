module
public import Geometry.OrdinaryHorizontalTests

@[expose] public section

/-! # The completed localization has exact extension and essential uniqueness for quasicategory targets -/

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

theorem extends_strictly (h : InvertsMarks i) (v : Trivial (MG.testMap h B))
    (a : Hom (ordinary D) B) (l : InvertsMarks a) : ∃ f : Hom A B, i.comp f = a := by
  let b := land (name a) (U := MG.selected (marks D) B) (fun _ x t _ => l x t)
  obtain ⟨s,r⟩ := Tamsamani.Transfer.section_of_lifts v.lifts
  have e : (b.comp s).comp (MG.testMap h B) = b :=
    Hom.ext fun t => r (b.app t)
  exact ⟨value (b.comp s),congrArg (fun u => value (Hom.comp u (incl (MG.selected (marks D) B)))) e⟩

theorem extend_raw (u : Presents i) [X.Quasicategory]
    (v : Trivial (MG.testMap u.arrows (nerve X))) (a : horizontal (ordinary D) ⟶ X)
    (l : Inverts (marks D) a) : ∃ f : horizontal A ⟶ X, horizontalMap i ≫ f = a := by
  obtain ⟨f,e⟩ := extends_strictly u.arrows v (onOrdinary a)
    ((marks_iff _).mpr (by rw [tested_ordinary]; exact l))
  exact ⟨tested f,by rw [← tested_pre,e,tested_ordinary]⟩

theorem unique_raw (u : Presents i) [X.Quasicategory] {a b : horizontal A ⟶ X}
    (h : horizontalMap i ≫ a = horizontalMap i ≫ b) : Related a b := by
  obtain ⟨f,rfl⟩ := tested_onto u.complete.fibrant a
  obtain ⟨g,rfl⟩ := tested_onto u.complete.fibrant b
  rw [← tested_pre,← tested_pre] at h
  exact tested_related (u.reflect (complete _) (by rw [tested_inj h]; exact .refl _))

theorem inverts_raw (u : Presents i) :
    Inverts (marks D) (horizontalMap i) :=
  fun x h => (Joyal.isIso_iff _).mp ((Bisimplicial.Underlying.weak_iff u.complete
    (Joyal.edgeOf (X := horizontal A) (i.app x))).mp (u.arrows _ h))

theorem presentation_test (u : Presents i)
    (v : ∀ {Z : Space.{1} 1}, CSS.Complete Z → Trivial (MG.testMap u.arrows Z)) :
    ExtensionTest (marks D) (horizontalMap i) where
  target := Bisimplicial.Underlying.underlying u.complete
  arrows := inverts_raw u
  extend := extend_raw u (v (complete _))
  unique := unique_raw u

theorem completion_test (h : MG.Ids D) :
    ExtensionTest (marks D) (horizontalMap (MG.localize h)) :=
  presentation_test (MG.presents h) (fun d => MG.localization h d)

end
end WeakUnits.Geometry.Rectangular
