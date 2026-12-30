module
public import WeakUnits.EnrichedFixedCompletion
public import WeakUnits.FillerFibrations

@[expose] public section

/-! # The space of simultaneous homotopies over a fixed value of a trivial fibration -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Outer (CompleteSegal ob)
open Outer.DK (Dense onHom onHomAt sends)
open Pasting (Homotopic HEquiv)
variable {A B : Category n} {X Y : Pre (theta (n+1))}
namespace Tracks
open Pasting (Simp Map)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
variable {S T : Simp} (f : Pasting.Map S T) (a b : S.obj 0)

def ends (i : Fin 2) : S.obj 0 := if i = 0 then a else b

abbrev base := T.constant (f.app a) 1

def space := Pasting.Fillers.space f (Pasting.Arc.border (ends a b))
  (Pasting.Arc.across (base f a))

theorem over (s : f.app a = f.app b) (i : Fin 2) :
    f.app (ends a b i) = atEnd (base f a) i := by
  unfold base ends
  rw [Pasting.Arc.constant]
  split
  · rfl
  exact s.symm

theorem acyclic (t : Pasting.TrivialFibration f) (s : f.app a = f.app b) :
    Acyclic (space f a b) :=
  Pasting.Fillers.of_trivial_fibration
    (Pasting.Arc.over f (ends a b) (base f a) (over f a b s)) t

theorem fixed (t : Pasting.TrivialFibration f) (s : f.app a = f.app b) :
    ∃ u : S.obj 1, atEnd u 0 = a ∧ atEnd u 1 = b ∧ f.app u = base f a := by
  obtain ⟨u,h,g⟩ := Pasting.Arc.lift_ends t (ends a b) (base f a) (over f a b s)
  exact ⟨u,h 0,h 1,g⟩

end Tracks
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
