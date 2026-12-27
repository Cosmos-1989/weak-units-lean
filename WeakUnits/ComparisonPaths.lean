module
public import WeakUnits.BoundaryTrace
public import WeakUnits.ProductComponents

@[expose] public section

/-! # The pure comparison test depends only on the labelling component -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

abbrev chartSpace (A : Four.{0}) (Z : Pre (siteCat 4)) := labels (nerve₄ A) Z

namespace ChartPath
variable (p : (chartSpace A Z).obj 1)
abbrev third := (at₄.cutLabels Z (A := A) (fun x => nomatch x)).app p
abbrev second := (at₃.cutLabels (Presents.lower₃ Z) (A := A) (fun x => nomatch x)).app (third p)
abbrev first := (at₂.cutLabels (Presents.lower₂ Z) (A := A) (fun x => nomatch x)).app (second p)
abbrev base := (at₁.cutLabels (Presents.lower₁ Z) (A := A) (fun x => nomatch x)).app (first p)

theorem along (k : InjectiveFibrant Z) (c : ComponentComparison (atEnd p 0)) :
    ComponentComparison (atEnd p 1) := by
  have a : InjectiveFibrant (Presents.lower₃ Z) := Lower.injective k
  have b : InjectiveFibrant (Presents.lower₂ Z) := Lower.injective a
  have d : InjectiveFibrant (Presents.lower₁ Z) := Lower.injective b
  have t := componentComparison_iff.mp c
  refine componentComparison_iff.mpr ⟨?_,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,e⟩ := t.objects y
    exact ⟨x,(Pasting.Arc.same (X := (low₀ Z).obj (peak 0))
      ((base p).app (x := peak 0) x)).symm.trans e⟩
  · exact at₁.covers_along _ (fun x => nomatch x) (first p) rims₁ d 0 1 t.arrows
  · exact middle_iff.mpr ⟨(at₂.full_iff _ _).mp
      (at₂.covers_along _ (fun x => nomatch x) (second p) rims₂ b 0 1 (planes t.middle)),
      (at₃.full_iff _ _).mp
        (at₃.covers_along _ (fun x => nomatch x) (third p) rims₃ a 0 1 (cubes t.middle))⟩
  · exact at₄.covers_along _ (fun x => nomatch x) p rims₄ k 0 1 t.top
  exact at₄.separates_along _ p k 0 1 t.separates

end ChartPath

theorem ComponentComparison.along {v' : AtThree.FullLabels A Z} (c : ComponentComparison v)
    (k : InjectiveFibrant Z) (e : (chartSpace A Z).cls v = (chartSpace A Z).cls v') :
    ComponentComparison v' := by
  obtain ⟨p,a,b⟩ := Pasting.Families.lift_eq (space_kan k (full (nerve₄ A)))
    (congrArg (allLabels _ _).components e)
  have h : atEnd ((asMaps _ _).app p) 0 = v := congrArg (asMaps _ _).app a
  have l : atEnd ((asMaps _ _).app p) 1 = v' := congrArg (asMaps _ _).app b
  rw [← l]
  exact ChartPath.along _ k (h.symm ▸ c)

theorem comparison_invariant {v' : AtThree.FullLabels A Z}
    (k : InjectiveFibrant Z) (e : (chartSpace A Z).cls v = (chartSpace A Z).cls v') :
    ComponentComparison v ↔ ComponentComparison v' :=
  ⟨fun c => c.along k e,fun c => c.along k e.symm⟩

end
end WeakUnits.Theta.Indexed
