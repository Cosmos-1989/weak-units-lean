module
public import WeakUnits.RealizeOrbitLists
public import WeakUnits.IntrinsicTopStrings

@[expose] public section

/-! # Reading square classes directly on strict globular products -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open Rewriting (Cell3 Steps3 top3 model3)
open Rewriting.Computad Rewriting.Syntax Words
noncomputable section
variable (P : Internal.Computad) {a : TopCells 3 P.T} {p q : List (TopCells 3 P.T)}
    {l : Steps3 P.syntax₃}

def underlyingTerms (p : List (TopCells 3 P.T)) := p.map fun x => (P.top x).val

abbrev factorClasses (p : List (TopCells 3 P.T)) := classes (P.underlyingTerms p)

theorem underlying_terms {x y : P.C.graph.Obj} (s : List (P.C.Top x y)) :
    P.underlyingTerms (s.map P.pack₃) = strip s := by
  unfold underlyingTerms strip
  rw [List.map_map]
  exact List.map_congr_left (fun t _ => (P.read_pack₃ t).1)

theorem underlying_product (u : StringOf P.T p a) :
    Product (top3 P.syntax₃) (P.underlyingTerms p) (P.top a).val := by
  obtain ⟨s,g,rfl⟩ := (P.factors_iff _).mp (P.strict_strings.mp u)
  rw [P.underlying_terms]
  exact g.product

theorem classes_injective (u : StringOf P.T p a) (v : StringOf P.T q a)
    (e : P.factorClasses p = P.factorClasses q) : p = q := by
  have r := (faithful_products (P.underlying_product u) (P.underlying_product v)).mp e
  obtain ⟨s,g,rfl⟩ := (P.factors_iff _).mp (P.strict_strings.mp u)
  obtain ⟨t,h,rfl⟩ := (P.factors_iff _).mp (P.strict_strings.mp v)
  rw [P.underlying_terms,P.underlying_terms] at r
  exact congrArg _ (strip_inj r)

theorem presents_history (h : P.Runs₃ a l) : (model3 P.syntax₃).presents (P.top a).val l :=
  (reading_iff _ _).mp ((P.runs_volume _ _).mp h)

end
end WeakUnits.StrictTower.Globes.Internal.Computad
