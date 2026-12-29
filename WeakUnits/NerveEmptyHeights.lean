module
public import WeakUnits.IsomorphicSubdomains
public import WeakUnits.ExactInclusion
public import WeakUnits.ComparisonConsequences

@[expose] public section

/-! # The nerves with empty higher layers are genuine extensions by the empty set -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource
open Indexed Cells.Plane Cells.Plane.Comparison
variable {n : Nat} {N : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}

def nerveSlice (i : Moving (Reduction.top n).i (FaceMap.ident _) N M) (h : Moving.Exact i) :
    Slice (pureNerve N) (pureNerve M) where
  atShape x t := ((i.atShape x.val).val PUnit.unit t)
  natural f t := i.natural f.val f.property ((Lower.included n).keep f.property) t
  injective x := (h x.val PUnit.unit).1
  surjective x := (h x.val PUnit.unit).2

theorem emptyEnd (N : System initial.{0} (site n)) : EmptyEnd (pureNerve N) :=
  fun v => nomatch v

abbrev slice₁ (P : Four.{0}) := nerveSlice (step₁ P) (exact₁ P)
abbrev slice₂ (P : Four.{0}) := nerveSlice (step₂ P) (exact₂ P)
abbrev slice₃ (P : Four.{0}) := nerveSlice (step₃ P) (exact₃ P)

theorem empty₂ (h : ∀ c, P.two.X c → False) (t : (nerve₂ P).obj (peak 2)) : False :=
  h _ ((t.cell (0 : Fin 1)).cell (0 : Fin 1))

theorem empty₃ (h : ∀ c, P.three.X c → False) (t : (nerve₃ P).obj (peak 3)) : False :=
  h _ (((t.cell (0 : Fin 1)).cell (0 : Fin 1)).cell (0 : Fin 1))

theorem empty₄ (h : ∀ c, P.four.X c → False) (t : (nerve₄ P).obj (peak 4)) : False :=
  h _ ((((t.cell (0 : Fin 1)).cell (0 : Fin 1)).cell (0 : Fin 1)).cell (0 : Fin 1))

end
end WeakUnits.Theta.Positive.PureSite.Extension
