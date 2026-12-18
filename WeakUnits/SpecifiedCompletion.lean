module
public import WeakUnits.ChosenExtensions
public import WeakUnits.CompletedEquivalence

@[expose] public section

/-! # Complete fibrant replacement preserving prescribed fillers (Section 13) -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

namespace Completion
open Entire SmallObject
open Outer
open Disks (pair)

namespace Specified
variable {I : Type} (J : I → Test (theta n)) (w : ∀ i, Realization.Local (J i).inc)

def combined : Keys n ⊕ I → Test (theta n)
  | .inl i => tests n i
  | .inr j => J j

abbrev obj (X : Pre (theta n)) := Fill.obj (combined J) X
abbrev map (a : Transform X Y) := Fill.map (combined J) a
abbrev unit (X : Pre (theta n)) := Fill.η (combined J) X
abbrev choose (i : I) (p : Transform (J i).src (obj J X)) :=
  Fill.choose (combined J) (.inr i) p

theorem complete (X : Pre (theta n)) : CompleteSegal (obj J X) :=
  criterion (Fill.fibrant _ _) (fun i => Fill.extends_all (combined J) X (.inl i))

theorem restrict_choice (i : I) (p : Transform (J i).src (obj J X)) :
    (J i).inc.thenMap (choose J i p) = p :=
  Fill.restrict_choice (combined J) (.inr i) p

theorem preserve (a : Transform X Y) (i : I) (p : Transform (J i).src (obj J X)) :
    (choose J i p).thenMap (map J a) = choose J i (p.thenMap (map J a)) :=
  Fill.preserved (combined J) a (.inr i) p

include w

theorem universal (X : Pre (theta n)) (k : CompleteSegal T) :
    TrivialFibration ((unit J X).into T) := by
  apply Fill.universal _ _ k.fibrant.injective
  rintro (i|i)
  · exact valid k i
  exact (KanFibration.trivial_iff (kan (J i).mono k.fibrant.injective)).mpr (w i _ k)

theorem equivalence (X : Pre (theta n)) : Realization.Local (unit J X) :=
  fun _ k => HEquiv.of_trivial (universal J w X k)

theorem pointwise (k : CompleteSegal X) : Pointwise (unit J X) :=
  (equivalence J w X).pointwise k (complete _ _)

theorem detects (f : Transform X Y) : Realization.Local f ↔ Pointwise (map J f) := by
  have d : (unit J X).thenMap (map J f) = f.thenMap (unit J Y) := Fill.natural _ _
  constructor
  · intro h
    exact (Local.cancel_left (equivalence J w X)
      (d.symm ▸ h.comp (equivalence J w Y))).pointwise (complete _ _) (complete _ _)
  intro h
  exact Local.cancel_right (equivalence J w Y) (d ▸ (equivalence J w X).comp h.local)

end Specified

end Completion
end
end Realization
end Positive
end WeakUnits.Theta
