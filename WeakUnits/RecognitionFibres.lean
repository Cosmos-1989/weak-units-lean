module
public import WeakUnits.FixedRectangles
public import WeakUnits.StrictWordValues

@[expose] public section

/-! # The coverage hypotheses of recognition on strict rectangular cells -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Diagram PureSite Thicken
namespace AtThree
open Native.String (point bead)
variable (D : Four.{0})

open FixedCells (rect ends₂ ends₃ pair Covers fixed)
open Fold.Top (two three)
variable {D} {R : Pre (siteCat 4)} (b : FullLabels D R)

def leg₁ {w} (t : D.one.X w) : ((rect R).obj obj₁).obj 0 :=
  b.app (x := some ((rectangles 4).obj obj₁)) (FourNerve.j₁ D t)

def leg₂ {w} (t : D.two.X w) : ((rect R).obj obj₂).obj 0 :=
  b.app (x := some ((rectangles 4).obj obj₂)) (FourNerve.j₂ D t)

def leg₃ {w} (t : D.three.X w) : ((rect R).obj obj₃).obj 0 :=
  b.app (x := some ((rectangles 4).obj obj₃)) (FourNerve.j₃ D t)

/-- Just the two surjectivity conditions used in Lemma 11.1 and the
    padding argument, for every strict parallel pair. -/
structure Coverage (b : FullLabels D R) : Prop where
  planes : ∀ w : D.one.Ends,
    Covers (ends₂ R) (leg₁ b w.src,leg₁ b w.tgt) (fun t : D.two.X w => leg₂ b t)
  cubes : ∀ w : D.two.Ends,
    Covers (ends₃ R) (leg₂ b w.src,leg₂ b w.tgt) (fun t : D.three.X w => leg₃ b t)

variable {b} (h : Coverage b)
include h

theorem Coverage.planes_at (w : D.one.Ends) :
    Covers (pair two (Presents.lower₂ R)) (edge (truncate b) w.src,edge (truncate b) w.tgt)
      (fun t : D.two.X w => plane (truncate b) t) := by
  have a := h.planes w
  rw [FixedCells.plane] at a
  have l : (fun t : D.two.X w => plane (truncate b) t) = (fun t => leg₂ b t) :=
    funext fun t => read_plane b t
  erw [l,read_edge,read_edge]
  exact a

theorem Coverage.cubes_at (w : D.two.Ends) :
    Covers (pair three (Presents.lower₃ R)) (plane (truncate b) w.src,plane (truncate b) w.tgt)
      (fun t : D.three.X w => cube (truncate b) t) := by
  have a := h.cubes w
  rw [FixedCells.cube] at a
  have l : (fun t : D.three.X w => cube (truncate b) t) = (fun t => leg₃ b t) :=
    funext fun t => read_cube b t
  erw [l,read_plane,read_plane]
  exact a

end AtThree

end Native
end
end WeakUnits.Cells
