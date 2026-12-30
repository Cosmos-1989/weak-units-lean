module
public import Geometry.StrictComparisonPrism
public import Geometry.DiagramImageTheorem

@[expose] public section

/-! # A single strict span equalizes both prescribed classes in the localization of diagrams -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Categories (Base)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {K : SSet.{1}} {i : WeakUnits.Geometry.Localization.original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open PureAmbient.Families
open Prescribed.Universal (IsComparison comparison_iff)
variable {A : J ⥤ Base Algebraic.source}
    {L : SSet.{1}} {j : WeakUnits.Geometry.Localization.original (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L}
open Categories (weak)
open Diagrams (pureArrow)
variable {D E : J ⥤ Base Algebraic.source}

def precompose (f : D ⟶ E) (b : ArrowAt j (Diagrams.pureNerve E) T) :
    ArrowAt j (Diagrams.pureNerve D) T :=
  (chosenHo j).map (X := atObj (Diagrams.pureNerve D))
    (Y := atObj (Diagrams.pureNerve E)) (pureArrow f) ≫ b

theorem precompose_rep (f : D ⟶ E) {b : ArrowAt j (Diagrams.pureNerve E) T}
    {p : Diagrams.pureNerve E ⟶ T} (e : ClassOf b p) :
    ClassOf (precompose f b) (pureArrow f ≫ p) := by
  unfold ClassOf at e
  subst b
  exact (chosenHo j).map_comp (X := atObj (Diagrams.pureNerve D))
    (Y := atObj (Diagrams.pureNerve E)) (Z := atObj T) (pureArrow f) p

variable (B : Fin 2 → J ⥤ Base Algebraic.source)

theorem prescribed_span (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (h : PositiveFibrant T) (d : ∀ x, PureAmbient.PresentedAt i (T.obj x))
    (a : ∀ k, ArrowAt j (Diagrams.pureNerve (B k)) T)
    (c : ∀ k, TestsAt m n (B k) (a k)) :
    ∃ M : J ⥤ Base Algebraic.source, ∃ f : ∀ k, M ⟶ B k,
      (∀ k x, weak Algebraic.source ((f k).app x)) ∧
      precompose (f 0) (a 0) = precompose (f 1) (a 1) := by
  obtain ⟨u⟩ := PureAmbient.each m h d
  obtain ⟨p,e⟩ := (natural_of_classes m n h d B a c).1
  have q (k) := (tests_iff m n h (A := B k) (e k)).mp (c k)
  obtain ⟨M,f,w,H,l⟩ := comparison_prism B p h u fun k =>
    (compares_iff h _ u).mpr (q k)
  exact ⟨M,f,w,(precompose_rep (f 0) (e 0)).symm.trans
    ((agree_after (chosenHo j) (chosenHo_inverts n) (fun k => pureArrow (f k) ≫ p k)
      H l).trans (precompose_rep (f 1) (e 1)))⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
