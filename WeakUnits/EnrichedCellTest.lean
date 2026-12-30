module
public import WeakUnits.EnrichedSelectorCriterion
public import WeakUnits.PointEvaluation

@[expose] public section

/-! # The strict selector test in cell coordinates before any outer admissibility assumption -/
namespace WeakUnits.Cells.Native.Enrichment.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open J (walking)
open Pasting (HEquiv)
open Pasting.Translation (Test IsPoint product_test test_iff)
open Globular.Products (onArrows projections)
variable {X Y : Model n} {t : (theta n).Obj}
variable {O : Type} {F : O → O → Model n} (D : Operation F) {x : O}
    {p : Vertex (F x x)} {f : Arrow (walking n) (F x x)} (h : Hits f p)
open Tower.Coord (name)

theorem hits_iff (f : Arrow (walking n) X) (u : J.Obj X) :
    Hits f (name X.val u) ↔ J.atPoint f = u := by
  constructor
  · intro e
    have w := (Tower.Coord.natural f.read (J.sole n).choose).symm.trans
      (e (name _ (J.sole n).choose))
    have k := congrArg (Tower.Coord.read X.val (a := .unit)) w
    rw [Tower.Coord.read_name,Tower.Coord.read_name] at k
    exact k
  intro e v
  let a := Tower.Coord.read (walking n).val v
  have w := Tower.Coord.natural f.read a
  rw [J.unique_value,e] at w
  exact (congrArg (app f (t := (theta n).pt))
    (Tower.Coord.name_read (U := (walking n).val) v)).symm.trans w

def Admissible :=
  ∀ x, ∃ u : J.Obj (F x x), ∃ f : Arrow (walking n) (F x x),
    J.atPoint f = u ∧ Pass D (name (F x x).val u) f

theorem test (b : n ≤ 3) : (tower D).Recursive ↔ Admissible D := by
  rw [recursive_iff]
  constructor
  · intro e x
    obtain ⟨p,v⟩ := e x
    obtain ⟨f,k,w⟩ := (proposition_14_2 D b p).1.mp v
    refine ⟨Tower.Coord.read (F x x).val p,f,(hits_iff _ _).mp ?_,?_⟩
    · rw [Tower.Coord.name_read]
      exact k
    · rw [Tower.Coord.name_read]
      exact w
  intro e x
  obtain ⟨u,t,v,k⟩ := e x
  exact ⟨_,(fixed D ((hits_iff t u).mpr v)).mpr k⟩

end
end WeakUnits.Cells.Native.Enrichment.Selection
