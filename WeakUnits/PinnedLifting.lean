module
public import WeakUnits.PinnedSpines

@[expose] public section

/-! # Pulling the relative Segal lifting property back to fixed endpoints -/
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

def bars (z : Points P S) : Map (edges z) ((Ran.ground P).spans S).space where
  app t :=
    ⟨⟨(),fun i => (P.obj (pt C)).constant (z i) _,fun _ => rfl⟩,
      fun i => (t i).val,fun i => Boundary.Pair.ext (at_node (t i) 0) (at_node (t i) 1)⟩
  natural u _ := Record.ext (Record.ext rfl (fun i => ((P.obj (pt C)).constant_natural (z i) u).symm))
    (fun _ => rfl)

def cols (S : Shape C) := ((Ran.ground P).spine S).map

theorem square (t : (atNodes P S z).toSimp.obj n) :
    (cols (P := P) S).app t.val = (bars z).app ((spine z).app t) :=
  Record.ext (Record.ext rfl (at_node t)) (fun _ => rfl)

theorem fixed_spine (h : (Ran.ground P).Spinal S) (z : Points P S) :
    TrivialFibration (spine z) := by
  intro Z U V i r s e
  have y : (r.post (atNodes P S z).incl).post (cols (P := P) S) = (s.post (bars z)).restr i :=
    PartialMap.ext fun t u => (square (r.val t u)).trans
      (congrArg (bars z).app (Pasting.val_eq e t u))
  obtain ⟨l,b,g⟩ := h i _ _ y
  let w : PartialMap V (atNodes P S z).toSimp :=
    ⟨fun {n} t u => ⟨l.val t u,funext fun j => congrArg
        (fun a : ((Ran.ground P).spans S).space.obj n => a.key.item j) (Pasting.val_eq g t u)⟩,
      fun f t u => Subtype.ext (l.natural f t u)⟩
  exact ⟨w,PartialMap.ext fun t u => Subtype.ext (Pasting.val_eq b t u),
    PartialMap.ext fun {n} t u => funext fun j => Subtype.ext
      (congrArg (fun a : ((Ran.ground P).spans S).space.obj n => a.item j) (Pasting.val_eq g t u))⟩

theorem segal (h : ∀ S, (Ran.ground P).Spinal S) : Segal P :=
  fun S z => .of_trivial (fixed_spine (h S) z)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
