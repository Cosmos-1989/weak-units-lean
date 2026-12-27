module
public import WeakUnits.PureRowSquares

@[expose] public section

/-! # Comparison on the pure site independently of the chosen complete model -/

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
variable {B : Four.{0}} {W : Pre (siteCat 4)} {w : AtThree.FullLabels B W}
    {Y : Pre (theta 4)} {u : Presents X Z} {t : Presents Y W}
    {p : StrictMap A B} {g : Transform X Y} {r : Transform Z W}

namespace Over

variable (u : Presents X Z) (t : Presents Y W)

/-- Extension from the actual restriction, when the presentation is
also an equivalence at the auxiliary empty coordinate. This holds for
the canonical replacement. -/
theorem extend (g : Transform X Y) (a : ∀ x, Pasting.HEquiv (u.compare.val x)) :
    ∃ r : Transform Z W, Over u t g r ∧
      ∀ s : Transform Z W, Over u t g s → Related r s := by
  have e := Entire.into_equiv (f := u.compare) a t.fibrant
  obtain ⟨m,h⟩ := e.onto ((CompleteDiagram.pureMap g).thenMap t.compare).plain
  refine ⟨Transform.forget m,?_,?_⟩
  · change ((restrictPure X).maps W).cls ((CompleteDiagram.pureMap g).thenMap t.compare).plain =
      ((restrictPure X).maps W).cls ((u.compare.into W).app (Transform.forget m).plain)
    rw [Transform.plain_forget]
    exact h.symm
  intro s k
  apply e.one
  rw [Transform.plain_forget]
  exact h.trans k

end Over

namespace PureRows

/-- The comparison condition at the start of Section 9. -/
def Comparison (u : Presents X Z) (v : AtThree.FullLabels A Z) :=
  ∃ l : Rectangular.Label A X, Matches u v l ∧ Rectangular.Tests A l

variable (k : Outer.CompleteSegal X) (x : Rect.Multi.Top X)
    (d : Outer.CompleteSegal Y) (y : Rect.Multi.Top Y)

include k x

theorem section_nine (u : Presents X Z) :
    Comparison u v ↔ ComponentComparison v := by
  constructor
  · rintro ⟨l,e,h⟩
    exact (comparison_iff k x e).mpr h
  intro c
  obtain ⟨l,e⟩ := matches_exist k u v
  exact ⟨l,e,(comparison_iff k x e).mp c⟩

theorem every_match (u : Presents X Z) :
    Comparison u v ↔ ∀ l : Rectangular.Label A X, Matches u v l → Rectangular.Tests A l := by
  rw [section_nine k x u]
  refine ⟨fun c _ e => (comparison_iff k x e).mp c,?_⟩
  intro h
  obtain ⟨l,e⟩ := matches_exist k u v
  exact (comparison_iff k x e).mpr (h l e)

theorem transfer {T : Pre (theta 4)} (u : Presents X Z) (s : Presents T Z)
    (l : Outer.CompleteSegal T) (z : Rect.Multi.Top T) :
    Comparison u v ↔ Comparison s v :=
  (section_nine k x _).trans (section_nine l z _).symm

include d y in
theorem unital_iff (c : Comparison u v) (b : Comparison t w)
    (a : ∀ z, Pasting.HEquiv (u.compare.val z)) :
    StrictMap.Unital p ↔ ∃ (g : Transform X Y) (r : Transform Z W),
      Over u t g r ∧ PureSquare p r v w := by
  obtain ⟨l,e,s⟩ := c
  obtain ⟨m,h,f⟩ := b
  rw [Rectangular.unital_iff k x s d y f]
  constructor
  · rintro ⟨g,i⟩
    obtain ⟨r,z,_⟩ := Over.extend u t g a
    exact ⟨g,r,z,(square_iff_rows k d z e h).mpr i⟩
  rintro ⟨g,_,z,i⟩
  exact ⟨g,(square_iff_rows k d z e h).mp i⟩

end PureRows

end
end WeakUnits.Theta.Indexed
