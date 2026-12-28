module
public import WeakUnits.EndFrameCancel

@[expose] public section

variable {width : Nat}

/-! # The comparisons between tensor factors supplied by the lower selector -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Ordinary
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Realization (send realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S}
    {a : B} {x : A.X a} {L : Layer A.next} {K : Layer L.next}
    {h : d < width} {j : d+1 < width}
noncomputable section

variable {Y : Layer K.next} {l : d+2 < width}

variable {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : LayerTest (n := 2) F v.products)

open WeakUnits.Tiles (Frame Bifunctor FullOn)
namespace EndFrame
variable {p q r s t z : Cells.Hom L x x}



abbrev base (d : Nat) := bd (A := PointModel.vertex d width) (a := ()) () ()
abbrev letter (d : Nat) : (Words d width).X (base d) := gen _ _

variable (D : Choice2 j l p Y)

def wordIso {b : (PointModel.vertex (d+1) width).Ends} (r s : (Words (d+1) width).X b) :
    Iso (category u p p) (D.arrows.val b r) (D.arrows.val b s) where
  to := D.cells.val (bd r s) ()
  inv := D.cells.val (bd s r) ()
  unit := (D.cells.mult (high l r s r) () ()).symm.trans (is_id u (D.loops _ _))
  counit := (D.cells.mult (high l s r s) () ()).symm.trans (is_id u (D.loops _ _))

abbrev factor : Cells.Hom K p p := D.arrows.val (base (d+1)) (letter _)

theorem full (e : WeakAt (U := F) (w.closed a) (AtTwo.node Y l p))
    (s t : Cells.Hom L x x) :
    FullOn ((hor u v w (p := s) (q := t)).right (factor D)) := by
  intro b c
  have g := (AtTwo.full_right u v (w.closed a) p D e s t).2 b c (letter _) (letter _)
  erw [is_id u (D.loops _ _)] at g
  exact g


end EndFrame

end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
