module
public import WeakUnits.RowFunctorIdentification
public import WeakUnits.RowBinaryComposition

@[expose] public section

/-! # Two composable labels at any shape occur together on one strict test object -/
namespace WeakUnits.Cells.Native.ModelFor.Enriched
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc)
open ModelFor.Horizontal (action pull)
open Tower (Strict)
variable {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
open ModelFor.Endpoints (presentation)
open Shift.Homs (compose)
open RowProduct (width)
theorem sample (u : (W.system.atShape t).X (bd x y)) (v : (W.system.atShape t).X (bd y z)) :
    ∃ (M : Model n) (p : Arrow M (hom r x y)) (q : Arrow M (hom r y z))
      (w : (M.val.system.atShape t).X PUnit.unit),
      ((Shift.view p).map.val t).app (m := 0) w = u ∧
      ((Shift.view q).map.val t).app (m := 0) w = v := by
  let X := presentation r x y
  let Y := presentation r y z
  let Z := ModelFor.pair X Y
  let i := Selector.first (W.marks (bd x y)) (W.marks (bd y z))
  let j := Selector.second (W.marks (bd x y)) (W.marks (bd y z))
  let p := map Z X i
  let q := map Z Y j
  let w := (Z.decode.map.val t).app (m := 0) (u,v)
  have a := congrArg (fun g => (Marking.Hom.map g |>.val t).app (m := 0) w) (map_square Z X i)
  have b := congrArg (fun g => (Marking.Hom.map g |>.val t).app (m := 0) w) (map_square Z Y j)
  have d := congrArg (fun g => (Marking.Hom.map g |>.val t).app (m := 0) (u,v)) Z.right
  exact ⟨Z.obj,p,q,w,a.trans (congrArg Prod.fst d),b.trans (congrArg Prod.snd d)⟩

end
end WeakUnits.Cells.Native.ModelFor.Enriched
