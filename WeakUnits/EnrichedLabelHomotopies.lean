module
public import WeakUnits.EnrichedRelativeTracks

@[expose] public section

/-! # The space of homotopies with prescribed endpoints and fixed labels is acyclic -/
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
open Theta.Direct (Interval)
open Realization (test)
variable {P : Space (site n)} {U V : Pre (theta n)}
    (d : Marking (Disks.globes n) P) (i : Mor P (restrict (site n) U))
    (j : (d.valid U).has i.plain) (f g : Transform U V)

def homotopies := space (test d i j V) f.plain g.plain

theorem equal (e : i.seq (arrow (site n) f) = i.seq (arrow (site n) g)) :
    (test d i j V).app f.plain = (test d i j V).app g.plain :=
  Subtype.ext (congrArg Mor.plain e)

theorem relative (t : Pasting.TrivialFibration (test d i j V))
    (e : i.seq (arrow (site n) f) = i.seq (arrow (site n) g)) :
    Acyclic (homotopies d i j f g) :=
  acyclic _ _ _ t (equal d i j f g e)

theorem interval (t : Pasting.TrivialFibration (test d i j V))
    (e : i.seq (arrow (site n) f) = i.seq (arrow (site n) g)) : Interval f g := by
  obtain ⟨u,l,r,_⟩ := fixed _ _ _ t (equal d i j f g e)
  have a : Transform.forget (atEnd u 0) = f := congrArg Transform.forget l
  have b : Transform.forget (atEnd u 1) = g := congrArg Transform.forget r
  rw [← a,← b]
  exact ⟨fun x => ⟨fun t v => (u.val x).app (t,v),fun w t v => (u.val x).natural w (t,v),
    fun _ => rfl,fun _ => rfl⟩,fun z w v => u.natural z (w,v)⟩

end Tracks
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
