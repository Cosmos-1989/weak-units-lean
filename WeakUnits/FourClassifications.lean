module
public import WeakUnits.ClassifiedStart

@[expose] public section

/-! # Realized native generators classify all four globular fibres -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
open Native.String (point)
open Fold (small large)
open AtThree (leg₁ leg₂ leg₃)
open CellLevel
variable {D : Four.{0}} {Z : Pre (siteCat 4)} (k : HomComparison D) (u : Presents (real D) Z)

abbrev objectAt (x : D.O) :=
  (canonicalLabel u).app (x := small (Disks.pair 4 0)) (point (first D) x)

abbrev topAt {w} (x : D.four.X w) :=
  (canonicalLabel u).app (x := large (Disks.pair 4 3)) (j₄ D x)

theorem objects_realized : Lists (K := Z.obj (small (Disks.pair 4 0))) False (objectAt u) :=
  (objects (D₀ D) PUnit.unit).send (u.equivalence _)

include k

theorem arrows (w : (Cells.objects D.O).Ends) :
    Census False (FixedCells.pair (Disks.pair 4 0) Z)
      (objectAt u w.src,objectAt u w.tgt) (fun x : D.one.X w => leg₁ (canonicalLabel u) x) :=
  (start k.hom₁ (objects (D₁ D) w)).pure u

theorem planes (w : D.one.Ends) :
    Census False (FixedCells.pair (Disks.pair 4 1) Z)
      (leg₁ (canonicalLabel u) w.src,leg₁ (canonicalLabel u) w.tgt)
      (fun x : D.two.X w => leg₂ (canonicalLabel u) x) :=
  (grow k.hom₁ (start k.hom₂ (objects (D₂ D) w))).pure u

theorem cubes (w : D.two.Ends) :
    Census False (FixedCells.pair (Disks.pair 4 2) Z)
      (leg₂ (canonicalLabel u) w.src,leg₂ (canonicalLabel u) w.tgt)
      (fun x : D.three.X w => leg₃ (canonicalLabel u) x) :=
  (grow k.hom₁ (grow k.hom₂ (start k.hom₃ (objects (D₃ D) w)))).pure u

theorem top (w : D.three.Ends) :
    Census True (FixedCells.pair (Disks.pair 4 3) Z)
      (leg₃ (canonicalLabel u) w.src,leg₃ (canonicalLabel u) w.tgt)
      (fun x : D.four.X w => topAt u x) :=
  (grow k.hom₁ (grow k.hom₂ (grow k.hom₃ (start k.hom₄ (last (D₄ D) w))))).pure u

end Classified

end
end WeakUnits.Theta.Indexed
