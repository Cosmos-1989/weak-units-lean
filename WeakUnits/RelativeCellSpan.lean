module
public import WeakUnits.CellwiseSpan
public import WeakUnits.NerveLocalPaths

@[expose] public section

/-! # The same span on small relative index categories -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Category Relative RelFun)
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed
open Rewriting.Construction.Tower.Replacement (withHoms)
noncomputable section
variable {J : Category.{0,0}} {R : Target (opposite J) (siteCat 4)}

open Rezk.Kan.Selected (middle)
open Ordinary (Change Zigzag)

variable {I : Relative.{0,0}} {Y : Target (opposite I.toCategory) (siteCat 4)}

/-- If the two original diagrams preserve a marking on the index
category, the middle functor of Proposition 12.3 also preserves it. -/
theorem relative_span (A : Fin 2 → RelFun I source) (i : Injective Y)
    (p : PresentsEach Y) (b : ∀ j, Labels (A j).toFun Y)
    (k : ∀ j a, ComponentComparison ((b j).mark a)) :
    ∃ M : RelFun I source, ∀ j, Nonempty (Change M (A j)) := by
  obtain ⟨M,m⟩ := proposition_12_3 (fun j => (A j).toFun) i p b k
  let S := middle laws (F := A 0) (Classical.choice (m 0))
  refine ⟨S,fun j => ?_⟩
  obtain ⟨f⟩ := m j
  exact ⟨⟨f.val,f.weak,f.natural⟩⟩

theorem relative_zigzag (A : Fin 2 → RelFun I source) (i : Injective Y)
    (p : PresentsEach Y) (b : ∀ j, Labels (A j).toFun Y)
    (k : ∀ j a, ComponentComparison ((b j).mark a)) :
    Zigzag (A 0) (A 1) := by
  obtain ⟨M,m⟩ := relative_span A i p b k
  exact .join (.rev (.step (Classical.choice (m 0)))) (.step (Classical.choice (m 1)))

end
end WeakUnits.Cells.Algebraic
