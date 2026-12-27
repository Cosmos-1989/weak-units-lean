module
public import WeakUnits.HomsFromPure
public import WeakUnits.ComparisonPaths
public import WeakUnits.FourLabelRecognition

@[expose] public section

/-! # A strict positive lift satisfies the recursive recognition theorem -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}

namespace Classified
open Native.Recognition
variable (q : Mor (nerve A) (Positive.restrict (site 4) X)) (u : Presents X Z)
    (k : InjectiveFibrant X) (c : ComponentComparison (restricted q u))

def asFamily : Native.Recognition.Family (tower A) (fun _ => X) := fun _ => q

include k c in
/-- The four-level test recovered from the pure label is precisely
surjectivity at every stage and bijectivity in the last hom. -/
theorem covers_from_pure : Covers (tower A) (asFamily q) := by
  refine ⟨fun _ => (objects_from_pure q u c).onto,
    fun w => (arrows_from_pure q u k c w).onto,
    fun w => (planes_from_pure q u k c w).onto,
    fun w => (cubes_from_pure q u k c w).onto,?_⟩
  intro w
  have t := top_from_pure q u k c w
  refine ⟨fun {_ _} e => t.one trivial _ _ e,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  exact t.onto x

theorem full_lift (h : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
    (s : Covers (tower A) (asFamily q)) :
    Recursive A ∧ ∃ f : Transform (real A) X, Realization.Pointwise f ∧
      (Realization.insert (marks A)).seq (arrow (site 4) f) = q := by
  obtain ⟨r,d⟩ := Native.Recognition.realization (U := tower A) (q := asFamily q) (fun _ => h) (fun _ => z) s
  have g := admissibility.mp r
  refine ⟨g,?_⟩
  change ∃ f : Transform (Realization.realize (marks A)) X, Realization.Pointwise f ∧
    (Realization.insert (marks A)).seq (arrow (site 4) f) = q
  rw [← g.marks]
  exact d .unit

end Classified

end
end WeakUnits.Theta.Indexed
