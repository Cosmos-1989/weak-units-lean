module
public import WeakUnits.PinnedTriangles
public import WeakUnits.DiscreteProjection

@[expose] public section

/-! # Recovering the variable short edge of a triangle with one edge fixed -/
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

open Pasting.ComponentsOf (pull)
variable (a : Obj P)

variable (r : C.Obj) (b d : Obj P)
open Pasting.Arc (fibre)

open Pasting.Coordinates (swap)
theorem joint_fibre {f : Map K L} {g : Map K M} (h : TrivialFibration (joint f g))
    (v : L.obj 0) : TrivialFibration ((fibre f v).incl.thenMap g) := by
  intro Z U V i x y e
  let t : PartialMap V (times L M) :=
    ⟨fun z u => (L.constant v _,y.val z u),
      fun l z u => Prod.ext (L.constant_natural v l).symm (y.natural l z u)⟩
  obtain ⟨l,d,u⟩ := h i (x.post (fibre f v).incl) t
    (PartialMap.ext fun z j => Prod.ext (x.val z j).property (Pasting.val_eq e z j))
  exact ⟨⟨fun z j => ⟨l.val z j,congrArg Prod.fst (Pasting.val_eq u z j)⟩,
    fun f z j => Subtype.ext (l.natural f z j)⟩,
    PartialMap.ext fun z j => Subtype.ext (Pasting.val_eq d z j),
    PartialMap.ext fun z j => congrArg Prod.snd (Pasting.val_eq u z j)⟩

variable (s : ∀ S, (Ran.ground P).Spinal S)
include s
theorem two : TrivialFibration (joint (left r a b d) (right r a b d)) :=
  TrivialFibration.seq (fixed_spine (s (rep r 2)) (triple a b d)) (edgesIso r a b d).trivial

theorem after (u : (Room P r a b).obj 0) :
    TrivialFibration ((fibre (left r a b d) u).incl.thenMap (right r a b d)) :=
  joint_fibre (two a r b d s) u

theorem before (u : (Room P r b d).obj 0) :
    TrivialFibration ((fibre (right r a b d) u).incl.thenMap (left r a b d)) :=
  joint_fibre (TrivialFibration.seq (two a r b d s) (swap _ _).trivial) u

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
