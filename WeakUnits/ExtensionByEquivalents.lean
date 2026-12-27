module
public import WeakUnits.ChangingTwoCells

@[expose] public section

/-! # The converse to the change lemma on every intermediate part -/

namespace WeakUnits.Cells.Plane.Comparison
open Native Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open Pasting.Arc (atEnd Joins Realizes Rel)
open PathCode Ribbon
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type} {Y : Pre (siteCat 2)}

open Theta.Indexed
namespace StrictInput
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} (a b : StrictInput G R)

/-- At fixed lower path, extendibility across an arbitrary subpresheaf
is invariant under replacement of the images of generating cells. -/
theorem extendible_iff (u : Presents T R) (k : Outer.CompleteSegal T)
    (z : Rect.Multi.Top T) (l : ComponentComparison a.label) (r : ComponentComparison b.label)
    (t : a.Assignment) (s : b.Assignment) (m : a.equivalent t)
    {D : Part (pureNerve (two G))} (i : Below (letters₂ G).core D)
    {g h : (space (letters₂ G).core (Presents.lower₂ R)).obj 1}
    (e : restricted (letters₂ G).core a.scene = atEnd g 0)
    (f : restricted (letters₂ G).core b.scene = atEnd g 1)
    (same : (select _ (letters₂ G).letterGlobes.old).app g =
      (select _ (letters₂ G).letterGlobes.old).app h)
    (e' : restricted (letters₂ G).core (a.replace t).scene = atEnd h 0)
    (f' : restricted (letters₂ G).core (b.replace s).scene = atEnd h 1) :
    Joins (select _ i) g (restricted D a.scene) (restricted D b.scene) ↔
    Joins (select _ i) h (restricted D (a.replace t).scene) (restricted D (b.replace s).scene) := by
  refine ⟨?_,a.lemma_11_1_of_equivalence b u k z l r t s m i e f same⟩
  intro j
  refine (a.replace t).lemma_11_1_of_equivalence (b.replace s) u k z l r
    a.assign b.assign (a.reverse t (l.recognizes u k z) m) i e' f' same.symm ?_
  rw [a.original,b.original]
  exact j

end StrictInput

end
end WeakUnits.Cells.Plane.Comparison
