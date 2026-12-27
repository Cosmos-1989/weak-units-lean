module
public import WeakUnits.MatchesRectangles

@[expose] public section

/-! # Naturality of the rectangular test under homotopies of the presentation -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
open FourNerve
variable {X : Pre (theta 4)}
variable {B : Four.{0}} {W : Pre (siteCat 4)} {w : AtThree.FullLabels B W}
    {Y : Pre (theta 4)} {u : Presents X Z} {t : Presents Y W}
    {p : StrictMap A B} {g : Transform X Y} {r : Transform Z W}

namespace PureRows
open Native.Recognition.Rectangular (square_iff restrictLabel single)
open Classified (asFamily restricted)
variable {l : Rectangular.Label A X} {m : Rectangular.Label B Y}
    (k : Outer.CompleteSegal X)

include k in
theorem lift_pure (u : Presents X Z) (l : Rectangular.Label A X) :
    ∃ v : AtThree.FullLabels A Z, Matches u v l := by
  obtain ⟨v,e⟩ := (read_equiv (all A) PUnit.unit u k.fibrant).onto
    ((post (nerve A) u).app l)
  exact ⟨v,e.symm⟩

include k in
/-- Compatibility can be checked before or after restriction. The result
also applies if neither source has yet been shown to have weak units. -/
theorem square_iff_rows (d : Outer.CompleteSegal Y)
    (a : Over u t g r) (e : Matches u v l) (h : Matches t w m) :
    PureSquare p r v w ↔ Rectangular.Compatible p g l m := by
  obtain ⟨q,b⟩ := positive_lift (N := all A) (a := PUnit.unit) u k.fibrant v
  obtain ⟨s,c⟩ := positive_lift (N := all B) (a := PUnit.unit) t d.fibrant w
  have z := square_iff (m := strict p) (g := fun _ => g)
    (q := asFamily q) (p := asFamily s)
    (u := single (T := tower A) l) (v := single (T := tower B) m)
    (fun _ => d) (fun _ => (strict_iff k e q).mp b) (fun _ => (strict_iff d h s).mp c)
  rw [PureSquare.positive_iff d a b c]
  exact ⟨fun j => z.mpr (fun _ => j) .unit,fun j => z.mp j.square .unit⟩

end PureRows

end
end WeakUnits.Theta.Indexed
