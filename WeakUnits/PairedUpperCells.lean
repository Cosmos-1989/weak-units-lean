module
public import WeakUnits.PairedUpperNerve
public import WeakUnits.RecursiveHoms

@[expose] public section

/-! # The top-globe test on the strict category of matched pairs -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open CellLevel
open PureSite.Term (skeletonOf on_skeleton)
namespace TopPairs
open UpperPaths (Tests extendSpace)
variable (h : LowerPath at₄ P R) (K : ∀ a, SegalFibrant (system 4) (R.obj a))

open Native.Labels.Arrays.LayerTest (all_beads)
open Collapse (topGlobe)
open FourNerve (first second third last)
theorem reads_four (A : Four.{0}) (t : (nerve₄ A).obj (peak 4)) :
    ∃ x, cell₄ A x = t := by
  obtain ⟨_,_,u,l⟩ := all_beads (N := first A) (t := (topGlobe 3).obj) (a := PUnit.unit) t
  obtain ⟨_,_,v,rfl⟩ := all_beads (N := second A) (t := (topGlobe 2).obj) u
  obtain ⟨_,_,w,rfl⟩ := all_beads (N := third A) (t := (topGlobe 1).obj) v
  obtain ⟨_,_,z,rfl⟩ := all_beads (N := last A) (t := (theta 0).pt) w
  exact ⟨⟨_,z⟩,l⟩

theorem test_cell {w : (D a).three.Ends} (x : Cell h a w) :
    ∃ z : ((R.obj a).obj (peak 4)).obj 1,
      (∀ j, atEnd z j = ((vertices h K j).val a).app (cell₄ (obj h K a) ⟨w,x⟩)) ∧
      (boundaryMap (R.obj a)).app z =
        Positive.PureSite.Upper.rim
          ((border₄.coord (obj h K a)).skin (Z := R.obj a) (h.path.val a)) (peak_real 4)
          (cell₄ (obj h K a) ⟨w,x⟩) := by
  rcases x with ⟨_,t,rfl⟩
  refine ⟨t.edge,fun j => (t.ends j).trans ?_,border₄.detects (fun i => (t.sides i).trans ?_)⟩
  · exact congrArg ((h.label j).val a).app (disk₄ (leg h K j a) ⟨w,⟨t.cell,t,rfl⟩⟩).symm
  let d := border₄.coord (obj h K a)
  exact (d.value (Z := R.obj a) (h.path.val a) (side₄ (obj h K a) w i)).symm.trans
    ((d.skin (Z := R.obj a) (h.path.val a)).congr (d.low _)
      ((on_skeleton _).mpr ⟨fun e => (nomatch e),up_low _⟩) (faces₄ (obj h K a) ⟨w,⟨t.cell,t,rfl⟩⟩ i).symm)

end TopPairs
end
end WeakUnits.Theta.Indexed
