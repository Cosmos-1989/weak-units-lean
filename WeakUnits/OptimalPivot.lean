module
public import WeakUnits.MinimizingBranches
public import WeakUnits.LabelledPadding

@[expose] public section

/-! # An optimal pair for the all-arms measure supplies a displacement pivot -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

/-- The minimization ranges over all comparable extreme pairs. -/
structure Selection (p : Alphabet.Word (two G)) where
  left : Sigma (Tagged G)
  right : Sigma (Tagged G)
  shield : Shield.Pair (widths E) (Construction.subject p) left right
  minimal : total (widths E) (Construction.subject p) left right = exterior (widths E) (readDisk p)

namespace Selection
variable (a : Selection p)

def pivot : Pivot (Tagged G) := ⟨_,a.left,a.right,a.shield⟩

def subst := a.pivot.subst
abbrev expanded := a.subst.word (name (widths E) p)

theorem amount : a.pivot.M = area (readDisk p) + 2 :=
  congrArg (· + 2) (same_area (widths E) p)

theorem count :
    number (widths E) (readDisk a.expanded) = number (widths E) (readDisk p) :=
  (a.subst.number_image (widths E) (Adjoin.controlled _).count (Construction.subject p)).trans
    (same_branches _ _)

theorem connected (h : Seamless (readDisk p)) : Seamless (readDisk a.expanded) :=
  a.subst.seamless_image (widths E) (Adjoin.controlled _).unsplit (Construction.connected p h)

theorem contract (h : Seamless (readDisk p)) (b : 2 ≤ number (widths E) (readDisk p)) :
    ∃ j, Pasting.Homotopic (Bar.induced (Term.change a.subst.nerve (name (widths E) p)))
      (Bar.induced (Bar.fix (Term.presentations (name (widths E) p)) j)) := by
  apply Slide.contracts_large (p := name (widths E) p) a.pivot.tileSlide.slide
    (a.connected h) (widths E)
  rw [same_branches]
  exact b

end Selection

theorem select (h : Seamless (readDisk p)) (b : 2 ≤ number (widths E) (readDisk p)) :
    Nonempty (Selection p) := by
  have s := simple_named (separated (widths E) p)
  obtain ⟨l,r,a,v⟩ := minimum_pair s (Construction.connected p h)
    (by rw [same_branches]; exact b)
  exact ⟨⟨l,r,a,v.symm⟩⟩

end
end WeakUnits.Cells.Plane.Paths.Arms
