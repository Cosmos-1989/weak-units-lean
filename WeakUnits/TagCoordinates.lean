module
public import WeakUnits.CollapsedSegments

@[expose] public section

/-! # Coordinates on the fibre of the marked projection -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Blocks.Shear (double)
variable {p q l : Nat}

open Blocks (jointAt within length collapse block joint_succ separated)
open Repetition (kept_column lost_iff drop_column)
variable (S : Shape C) (x : Vtx S.len → Nat)

open Pasting.Arc (fibre)

abbrev Tag (A : Marks (disk C) P) (x : Vtx S.len → Nat) :=
  ∀ i, ((repeats A).obj (x i)).obj 0

abbrev fibreAt (A : Marks (disk C) P) (x : Vtx S.len → Nat) (b : Tag S A x) :=
  fibre ((projection A S).val x) b

variable {S x} (b : Tag S A x)

def points (b : Tag S A x) : Points P S :=
  fun i => (node P (horizontal C (x i)) 0).app (b i).val

def prescribed : (fixedBlocks S x (points b)).obj 0 := fun i =>
  ⟨(b i).val,funext fun v => (independent c (b i) v).symm.trans
    ((P.obj (pt C)).constant_zero (points b i)).symm⟩

include c in
theorem as_pinned (t : (fibreAt S A x b).toSimp.obj n) :
    (atNodes P (Blocks.cell S x) (expanded S x (points b))).has t.val.val :=
  all_points S x (points b) t.val.val ((fixedBlocks S x (points b)).constant (prescribed c b) n)
    (funext fun i => congrArg (fun v : ((repeats A).obj (x i)).obj n => v.val) (congrFun t.property i))

def standard := fibre (views S x (points b)) (prescribed c b)

def pinIso : SimpIso (fibreAt S A x b).toSimp (standard c b).toSimp where
  to :=
    { app {n} t := ⟨⟨t.val.val,as_pinned c b t⟩,funext fun i => Subtype.ext
        (congrArg (fun v : ((repeats A).obj (x i)).obj n => v.val) (congrFun t.property i))⟩
      natural _ _ := rfl }
  inv :=
    { app {n} t := ⟨⟨t.val.val,part_of_blocks S x A t.val.val fun i =>
        (congrArg (allMarked A (x i)).has (congrArg Subtype.val
          (congrFun t.property i))).mpr ((allMarked A (x i)).stable (Arrow.drop n) (b i).property)⟩,
        funext fun i => Subtype.ext (congrArg (fun v : (chains (points b i) (x i)).toSimp.obj n =>
          v.val) (congrFun t.property i))⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

def coordinates :=
  ((pinIso c b).to.thenMap (standard c b).incl).thenMap (joins S x (points b))

include k in
theorem coordinates_equiv (s : ∀ S, (Ran.ground P).Spinal S) :
    HEquiv (coordinates c b) :=
  (HEquiv.of_iso (pinIso c b)).comp (on_blocks k S x (points b) s (prescribed c b))

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
