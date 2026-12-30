module
public import WeakUnits.PairedUpperComparison
public import WeakUnits.CellwiseSpan

@[expose] public section

/-! # Proposition 12.3 with the actual pure comparison on the common strict diagram -/
namespace WeakUnits.Cells.Algebraic
open Ordinary (Category Relative RelFun)
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed
open Rewriting.Construction.Tower.Replacement (withHoms)
noncomputable section
variable {J : Category.{0,0}} {R : Target (opposite J) (siteCat 4)}
open Pasting.Arc (atEnd)
open View (height₄)
variable {A B : Diagram J}

def leg (f : WeakChange (C := source) A B) :
    Projection (recDiagram A).strict (recDiagram B).strict where
  val a := (f.val a).val
  natural g := congrArg Subtype.val (f.natural g)

abbrev pureDiagram (A : Diagram J) := height₄.source (recDiagram A).strict

abbrev pullComparison (f : WeakChange (C := source) A B) (b : Labels B R) :=
  (b.pull (leg f)).label

theorem labelled_span (A : Fin 2 → Diagram J) (i : Injective R)
    (p : PresentsEach R) (b : ∀ j, Labels (A j) R)
    (k : ∀ j a, ComponentComparison ((b j).mark a)) :
    ∃ M : Diagram J, ∃ f : ∀ j, WeakChange (C := source) M (A j),
      ∃ z : (maps (pureDiagram M) R).obj 1, ∀ j,
        atEnd z j = pullComparison (f j) (b j) := by
  obtain ⟨H⟩ := common_of_presentations p i
  have t (j) (a) := componentComparison_iff.mp (k j a)
  let D := ModelDiagram.sides (fun j => recDiagram (A j)) b
  have c : D.Comparison :=
    ⟨⟨fun a j => (t j a).objects,fun j a => (t j a).arrows,fun j a => (t j a).middle⟩,
      fun j a => (t j a).top,fun j a => (t j a).separates⟩
  let P := PairedTower.build D H c.middle
  let S := MarkedSpan.construct H c (fun j => (recDiagram (A j)).source)
  let M := ModelDiagram.assemble S.middle
  let q := fun j => ModelDiagram.transformation (recDiagram (A j)) S.middle
    (S.span.leg j) (S.covers j)
  obtain ⟨z,l,_⟩ := TopPairs.compare P.comparison H.segal H
  exact ⟨cellDiagram M,fun j => ⟨(q j).val,(q j).weak,(q j).natural⟩,z,l⟩

end
end WeakUnits.Cells.Algebraic
