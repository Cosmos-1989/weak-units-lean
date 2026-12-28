module
public import WeakUnits.MatchedSquares

@[expose] public section

/-! # Inclusion of each matched hom in the original multisimplicial set -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

open Theta.Direct.Grid.Fibres (changeIndex)
variable {W : Pre (grid m)} {Z : Space.{0} m}

def Homs.shape : ∀ {m} {Z : Space.{0} m}, Homs X m Z → Shape m → Shape n
  | _, _, .root, t => t
  | _, _, .step u _, t => u.shape (cons 1 t)

def Homs.incl : ∀ {m} {Z : Space.{0} m} (u : Homs X m Z) (t : Shape m) {k},
    Z.pt t k → X.pt (u.shape t) k
  | _, _, .root, _, _, x => x
  | _, _, .step u _, t, _, x => u.incl (cons 1 t) x.val

theorem Homs.mono (u : Homs X m Z) (t : Shape m) :
    Function.Injective (u.incl t (k := k)) := by
  induction u with
  | root => exact fun _ _ e => e
  | step _ _ ih => exact fun _ _ e => Subtype.ext (ih (cons 1 t) e)

variable {p : Link U X} {b : Boxes U m W} {h : Homs X m Z} {l : Link W Z}

theorem Matches.index (v : Matches p b h l) (t : Shape m) :
    idx (h.shape t) = b.shape (idx t) := by
  induction v with
  | root => rfl
  | step _ _ ih => exact ih (cons 1 t)

/-- A representative in the chart of the iterated fibre maps into the
original chart. Its underlying grid simplex and its discrete class
are the images under the two ambient inclusions. -/
theorem Matches.representative (v : Matches p b h l) (t : Shape m)
    (x : (H l.row).pt t 0) :
    ∃ y : (H p.row).pt (h.shape t) 0,
      (changeIndex U (v.index t)).app (p.chart.map.app y.val) =
        (b.incl (idx t)).app (l.chart.map.app x.val) ∧
      p.name.app (k := 0) (cls (H p.row) y) =
        h.incl t (l.name.app (k := 0) (cls (H l.row) x)) := by
  induction v with
  | root => exact ⟨x,rfl,rfl⟩
  | step _ a ih => exact ih (cons 1 t) (assemble a x)

end
end WeakUnits.Tamsamani.Fibres
