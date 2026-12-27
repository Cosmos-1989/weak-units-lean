module
public import WeakUnits.PaddingGrade

@[expose] public section

/-! # Simultaneous comparison across the free alphabets of each fixed graph -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison
variable {Y : Pre (siteCat 2)}

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}

namespace Values
variable (v : Values (paths E) Y)

def BelowGrade (c : Grading E) (r : Paths.Rank) : Prop :=
  ∀ {G : (paths E).Ends → Type} (a : Domain G) (f : v.Assignment G)
    (w : a.terms.New), Paths.order (c.measure w.val) r → (v.problem a f).Ready w

variable (η : v.Units) (k : Target 2 Y) (c : Grading E)
    (p : v.UnitTest η) (cls : v.Changes η)
include k c p cls

/-- Only the *proper factors* of the enlarged word enter the recursion.
    The chosen substitution need not decrease the rank on the word itself. -/
theorem step (a : Domain G) (f : v.Assignment G) (w : a.terms.New)
    (old : v.BelowGrade c (c.measure w.val)) :
    (v.problem a f).Ready w := by
  by_cases h : Seamless (readDisk w.val)
  · rcases Nat.lt_or_ge (number (widths E) (readDisk w.val)) 2 with t|t
    · intro g m L W
      exact (a.terms.stage w).path_contraction _ _ m k.fibrant
        (Classical.choice (Panel.small (widths E) w.property.2 (Nat.le_of_lt_succ t))) W
    obtain ⟨R,null,g,smaller⟩ := c.padded w.val h t
    let u := a.lift (widths E) w
    let S := v.problem a.marked (v.mark f)
    let F := v.insert η (v.mark f) a.marked u R g
    have before : S.Prior u := fun z e =>
      old a.marked (v.mark f) z (c.original w.val e)
    have after : F.target.Prior F.word := fun z e =>
      old (Domain.all _) (v.extend η (v.mark f)) z (smaller e)
    have conn : S.Connected u :=
      (letters₂ (Tagged G)).connected a.marked.closed a.marked.generators u
    obtain ⟨b⟩ := cls a.marked (v.mark f) u R g
    have j : F.Padding :=
      ⟨null,v.inputs η (v.mark f) a.marked u R g p,b.representatives,b.available⟩
    exact v.forget_marks a f w (widths E) h
      (S.terms.inductive_step S.maps k u conn before (F.seed j k conn after))
  exact Panel.automatic a.closed a.generators (v.maps a f) (widths E) k.fibrant w h

theorem all_rank (r : Paths.Rank) :
    ∀ {G : (paths E).Ends → Type} (a : Domain G) (f : v.Assignment G) (w : a.terms.New),
      c.measure w.val = r → (v.problem a f).Ready w := by
  induction r using Paths.founded.induction with
  | h r ih =>
    intro G a f w eq
    subst r
    apply v.step η k c p cls a f w
    intro H b t z e
    exact ih _ e b t z rfl

theorem relative_by (a : Domain G) (f : v.Assignment G) : (v.problem a f).Relative :=
  a.terms.induction (v.maps a f) k.fibrant.injective (fun w => v.all_rank η k c p cls _ a f w rfl)

omit c p cls in
theorem relative (d : ContractsPadding E) (p : v.UnitTest η) (cls : v.Changes η)
    (a : Domain G) (f : v.Assignment G) :
    (v.problem a f).Relative :=
  v.relative_by η k (.routes d) p cls a f

end Values

end Comparison

end
end WeakUnits.Cells.Plane
