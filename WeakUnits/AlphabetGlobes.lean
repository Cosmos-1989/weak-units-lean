module
public import WeakUnits.AlphabetComparison

@[expose] public section

/-! # The generating attachment indexed by the given letters -/

namespace WeakUnits.Cells.Native.Alphabet
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Diagram PathRestriction
open Theta.Positive.PureSite.Term (Closed sections)
noncomputable section
variable {n : Nat} {N : System initial.{0} (site n)} {E : Type} (L : Alphabet N E)
    {Z : Pre (siteCat n)} {D F : Word N → Prop}

abbrev index (i : E) : Subtype L.generated := ⟨L.letter i,i,rfl⟩

/-- Attach the generating globes indexed by the original alphabet,
including any generators with the same boundary. -/
def letterGlobes : Site.Globes (Term.skeletonOf (pureNerve N)) L.core
    ((bound n).sk (peak n)) E where
  atCell i := L.atomic.globes.atCell (L.index i)
  old := L.atomic.globes.old
  land i := L.atomic.globes.land (L.index i)
  boundary i := L.atomic.globes.boundary (L.index i)
  cover := by
    intro x s h u
    obtain ⟨⟨y,⟨i,rfl⟩⟩,f,k⟩ := L.atomic.globes.cover s h u
    exact ⟨i,f,k⟩
  separate := by
    intro x i j s t a b e
    obtain ⟨h,k⟩ := Sigma.mk.inj
      (L.atomic.globes.separate (L.index i) (L.index j) s t a b e)
    obtain rfl := L.injective (congrArg Subtype.val h)
    cases eq_of_heq k
    rfl

theorem slot_at {m} (t : (space (full (pureNerve N)) Z).obj m) (i : E) :
    (Site.Globes.slot L.letterGlobes Z i).app ((select Z (top L.core)).app t) =
      t.val (L.letter i) trivial :=
  t.congr _ _ ((pureNerve N).ident (L.letter i))

end
end WeakUnits.Cells.Native.Alphabet
