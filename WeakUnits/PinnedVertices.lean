module
public import WeakUnits.SingleBlocks
public import WeakUnits.RelativeSpine

@[expose] public section

/-! # Fibrant evaluation and restriction at a prescribed list of vertices -/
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

abbrev Obj (P : Space (outer C)) := (P.obj (pt C)).obj 0
abbrev Points (P : Space (outer C)) (S : Shape C) := Vtx S.len → Obj P

def nodes (P : Space (outer C)) (S : Shape C) :
    Map (P.obj S) (Pasting.Families.pi (fun _ : Vtx S.len => P.obj (pt C))) :=
  ⟨fun t i => (node P S i).app t,fun u t => funext fun i => (node P S i).natural u t⟩

def atNodes (P : Space (outer C)) (S : Shape C) (z : Points P S) :=
  Pasting.Arc.fibre (nodes P S) z

variable {z : Points P S} {w : Points P D}

theorem at_node (t : (atNodes P S z).toSimp.obj n) (i : Vtx S.len) :
    (node P S i).app t.val = (P.obj (pt C)).constant (z i) n := congrFun t.property i

def along (f : Hom S D) (l : Increasing f.outer) (e : ∀ i, w (atVertex f.outer i) = z i) :
    Map (atNodes P D w).toSimp (atNodes P S z).toSimp where
  app t := ⟨(act P f l).app t.val,funext fun i => (pointed f l i t.val).trans
    ((at_node t _).trans (congrArg (fun a => (P.obj (pt C)).constant a _) (e i)))⟩
  natural u t := Subtype.ext ((act P f l).natural u t.val)

theorem all_disjoint (S : Shape C) :
    @Probes.Disjoint (wreath C) S (outer C) (Vtx S.len) (fun _ => pt C)
      (atPoint S) := by
  rintro D ⟨i,f,h⟩ ⟨j,g,l⟩ e
  have a : i = j := Fin.ext (congrArg (fun r : Hom D S => r.outer.atV 0 (Nat.zero_le _)) e)
  subst j
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (horizontal_ext (Arrow.ext fun u h =>
    Nat.le_antisymm (Nat.le_trans (f.outer.bound u h) (Nat.zero_le _))
      (Nat.le_trans (g.outer.bound u h) (Nat.zero_le _))))))

include k in
theorem nodes_kan (S : Shape C) : KanFibration (nodes P S) :=
  @Probes.fibration (wreath C) S (outer C) P (Vtx S.len) (fun _ => pt C)
    (atPoint S) (fun _ => bright (fromPoint _)) k (all_disjoint S)

include k in
theorem kan (z : Points P S) : KanObject (atNodes P S z).toSimp :=
  Pasting.Over.kan _ (nodes_kan k S) z

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
