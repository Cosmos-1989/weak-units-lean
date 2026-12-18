module
public import WeakUnits.NamedColumns

@[expose] public section

/-! # Reading an expanded shape at all blocks and all joining edges -/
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

open Pasting.Families (pi atCoord same)
variable (z : Points P S)

def expanded : Points P (Blocks.cell S x) := fun v => z (atVertex (project S x).outer v)

theorem expanded_at (i : Vtx S.len) (u : Vtx (x i)) :
    expanded S x z (pos x i u) = z i := congrArg z (project_at S x i u)

abbrev expandedCells := (atNodes P (Blocks.cell S x) (expanded S x z)).toSimp
abbrev fixedBlocks := pi (fun i => (chains (z i) (x i)).toSimp)

def view (i : Vtx S.len) :
    Map (expandedCells S x z) (chains (z i) (x i)).toSimp :=
  along (insert S x i) (insert_inc S x i) (fun u => by
    erw [insert_outer]
    exact expanded_at S x z i u)

def views : Map (expandedCells S x z) (fixedBlocks S x z) :=
  ⟨fun t i => (view S x z i).app t,fun u t => funext fun i => (view S x z i).natural u t⟩

def joining (j : Fin S.len) : Map (expandedCells S x z) (line z j) :=
  along (P := P) (S := susp (S.slot j)) (D := Blocks.cell S x)
    (z := pair (P := P) (z j.castSucc) (z j.succ)) (w := expanded S x z)
    (named (Blocks.cell S x) (jointAt x j) (external_eq S x j))
    (named_inc (Blocks.cell S x) (jointAt x j) (external_eq S x j))
    (fun i => by
      induction i using Fin.cases with
      | zero => exact expanded_at S x z j.castSucc (Fin.last _)
      | succ j0 =>
        obtain rfl : j0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        change expanded S x z (jointAt x j).succ = z j.succ
        erw [joint_succ]
        exact expanded_at S x z _ _)

def joins : Map (expandedCells S x z) (edges z) :=
  ⟨fun t j => (joining S x z j).app t,fun u t => funext fun j => (joining S x z j).natural u t⟩

def further (z : Points P S) := Pasting.Families.map
  (fun i => spine (constantAt (z i) (x i)))

theorem read_named {r : C.Obj} {i : Fin D.len} (e : D.slot i = r)
    {w : Points P D} {a b : Obj P} (ha : w i.castSucc = a) (hb : w i.succ = b)
    (g : Map (atNodes P D w).toSimp (Room P r a b))
    (q : ∀ {n} (t : (atNodes P D w).toSimp.obj n),
      (g.app t).val = (act P (named D i e) (named_inc _ _ _)).app t.val) :
    same (one w i) g := by
  subst r a b
  have h : g = one w i := Map.ext fun t => Subtype.ext (q t)
  subst g
  exact Pasting.Families.refl _

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
