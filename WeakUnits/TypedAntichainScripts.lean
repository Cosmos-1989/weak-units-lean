module
public import WeakUnits.AntichainComposition
public import WeakUnits.StrictDiscreteCells

@[expose] public section

/-! # Reading enlarged globes in a free strict three-category -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting.Marked Rewriting.Syntax
variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {x y : Rewriting.Cell P.syntax₂} {p : Script P.syntax₃ I} {q : Script P.syntax₃ J}

theorem expand_reads (b : P.C.barPlane.Globe₂) :
    Reads b.principal.val x p ↔
    (P.top (P.expand b).val).val.src = x ∧ Realizes p (P.top (P.expand b).val).val := by
  rw [(P.expand_spec b).1]
  exact reads_expansion_iff

theorem same_globe {b c : P.C.barPlane.Globe₂}
    (l : Reads b.principal.val x p) (r : Reads c.principal.val y q) :
    b = c ↔ b.src = c.src ∧ x = y ∧ Turns (unnamed p) (unnamed q) := by
  rw [← same_diagram l r]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rintro ⟨k,e⟩
  exact Based.same (Label.globe_ext e) 0 (Nat.zero_le _) k

/-- A named history on the given actual arrow determines a unique enlarged
globe exactly when no distinct occurrences are forced into an order. -/
theorem discrete_globe {a : TopCells 3 P.T} (h : Realizes p (P.top a).val) :
    (∀ i j, ¬ Earlier p i j) ↔
      ∃ b : P.C.barPlane.Globe₂, (P.expand b).val = a ∧
        Reads b.principal.val (P.top a).val.src p ∧
        ∀ c : P.C.barPlane.Globe₂, (P.expand c).val = a → c = b := by
  constructor
  · intro k
    rw [earlier_eq] at k
    let t : P.DiscretePart := ⟨a,(P.independent_iff a).mpr (h.discrete_iff.mpr k)⟩
    refine ⟨P.compress t,congrArg Subtype.val (P.expand_compress t),?_,?_⟩
    · rw [P.expand_reads,P.expand_compress]
      exact ⟨rfl,h⟩
    intro c e
    exact (P.compress_expand c).symm.trans (congrArg P.compress (Subtype.ext e))
  rintro ⟨_,_,g,_⟩
  exact g.valid.2

end
end WeakUnits.StrictTower.Globes.Internal.Computad
