module
public import WeakUnits.PositiveGraph

@[expose] public section

/-! # Passing the spine condition from a positive source to the unital extension -/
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

open Boundary (under Tests Good)
open Pasting (StringDiagram)
variable {X Y : Pre (wreath C)} {Q : Space (outer C)} {B₀ : Support C}

variable (f : Mor P (restrict (outer C) X))
theorem diagram_square (R : Shape C) :
    (((Ran.ground P).spine R).map.thenMap (strings P R).to).thenMap (graphMap f R).map =
      ((f.val R).thenMap ((Boundary.closed W.step X).spine R).map).thenMap
        ((Boundary.closed W.step X).strings R).to :=
  Map.ext fun _ => StringDiagram.Entry.ext
    (fun _ => f.natural _ _ _) (fun _ => f.natural _ _ _)

include k in
theorem unital_spine (B₀ : Support C) (W : Wide C) (l : InjectiveFibrant X)
    (w : f.Weak) (s : ∀ S, (Ran.ground P).Spinal S) (R : Shape C) :
    (Boundary.closed W.step X).Spinal R := by
  have e := ((HEquiv.of_trivial (s R)).comp (HEquiv.of_iso (strings P R))).comp
    (graphEquiv k ((forms C).restrict_fibrant l) w R)
  rw [diagram_square (W := W)] at e
  intro K U V i
  exact (KanFibration.trivial_iff ((Boundary.tests l B₀.wreathSystem W.step).spine_fibration R)).mpr
    (HEquiv.cancel_left (w R) (HEquiv.cancel_right (HEquiv.of_iso
      ((Boundary.closed W.step X).strings R)) e)) i

include k in
theorem ends_kan : KanObject (Ran.ground P).ends := by
  intro K U V i v t
  let a : PartialMap U (P.obj (pt C)) :=
    ⟨fun z h => (t.val z h).left,fun u z h => congrArg Boundary.Pair.left (t.natural u z h)⟩
  let b : PartialMap U (P.obj (pt C)) :=
    ⟨fun z h => (t.val z h).right,fun u z h => congrArg Boundary.Pair.right (t.natural u z h)⟩
  obtain ⟨x,h⟩ := Probes.object_kan k _ i v a
  obtain ⟨y,l⟩ := Probes.object_kan k _ i v b
  exact ⟨⟨fun z e => ⟨(),x.val z e,y.val z e,rfl,rfl⟩,fun u z e =>
    Boundary.Pair.ext (x.natural u z e) (y.natural u z e)⟩, PartialMap.ext fun z e =>
      Boundary.Pair.ext (Pasting.val_eq h z e) (Pasting.val_eq l z e)⟩

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
