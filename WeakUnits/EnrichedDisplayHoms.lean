module
public import WeakUnits.EnrichedTrackTransport
public import WeakUnits.RecursiveRealizationTheorem

@[expose] public section

/-! # Comparison from any recursive realization of an input hom to its specified mapping object -/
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
open Cells.Native.Globular (Display recursive)
open Theta.Direct (Interval)
namespace Comparison
variable (p : Comparison A X) (q : Comparison B Y) {x y : A.O}
variable (P : Display (A.hom x y))

def split {M : Model n} (Q : Display M) : RealizedProduct.Inverse Q.compare :=
  RealizedProduct.inverse (Realization.complete _).fibrant.injective Q.complete.fibrant.injective Q.weak

def fromDisplay : Transform P.obj (p.targetHom x y) :=
  (split P).map.thenMap (p.compare x y)

theorem from_agrees :
    Related (P.compare.thenMap (p.fromDisplay P)) (p.compare x y) :=
  Related.post (r := P.compare.thenMap (split P).map) (s := Transform.id _) (split P).left
    (p.compare x y)

theorem from_equiv : Pointwise (p.fromDisplay P) :=
  fun t => HEquiv.cancel_left (P.weak t)
    (HEquiv.transport (Rect.Direct.component (p := P.compare.thenMap (p.fromDisplay P))
      (q := p.compare x y) (p.from_agrees P) t).symm (p.correct x y t))

theorem only (u : Transform P.obj (p.targetHom x y)) :
    Interval u (p.fromDisplay P) ↔ Related (P.compare.thenMap u) (p.compare x y) := by
  have k : InjectiveFibrant (p.targetHom x y) := (p.target.hom (p.point x) (p.point y)).fibrant.injective
  rw [Theta.Direct.Interval.iff_related k]
  exact ⟨fun e => (e.pre P.compare).trans (p.from_agrees P),
    fun e => (Entire.into_equiv P.weak k).one (e.trans (p.from_agrees P).symm)⟩

end Comparison
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
