module
public import WeakUnits.BlockInclusions

@[expose] public section

/-! # Projection from a repeated cell to all its strings of marked arrows -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

abbrev pieces (S : Shape C) :=
  (Extension.diagram A S).reindex (Blocks.includeBlocks S)

def read (S : Shape C) (x : Vtx S.len → Nat) (i : Vtx S.len) :
    Map ((pieces A S).obj x) ((repeats A).obj (x i)) := by
  refine Pasting.ComponentsOf.cut (act P (insert S x i) (insert_inc _ _ _)) ?_
  intro n t h f e
  let l := Theta.lift (susp C.pt) f
  let u : (cell (outer C) (disk C) () (atPoint S i)).To (Blocks.entry S x) :=
    ⟨mul l (insert S x i),bright (e.comp (insert_inc _ _ _)),
      (Theta.assoc _ _ _).trans ((congrArg (mul l) (insert_proj S x i)).trans
        (comp_constant i _ _))⟩
  exact (congrArg (A.sub ()).has (P.comp l (insert S x i) (bright e) (bright (insert_inc _ _ _)) t)).mpr
    (h () (atPoint S i) u)

theorem read_square (f : Blocks.arrows x y) (i : Vtx S.len) (t : ((pieces A S).obj y).obj n) :
    (read A S x i).app (((pieces A S).res f).app t) =
      (chainMap A (f i)).app ((read A S y i).app t) := by
  have b := (grow S f).mem.1
  let r := Theta.lift (horizontal C (x i)) (f i).val
  have w := (f i).property.comp (insert_inc S y i)
  refine Subtype.ext ((P.comp (insert S x i) (leg (grow S f)) (bright (insert_inc _ _ _)) (bright b)
    t.val).trans ?_)
  exact (by_arrow (P := P) (h := (insert_inc _ _ _).comp b) (l := w)
    (insertion_square f i) t.val).trans
      (P.comp r (insert S y i) (bright (f i).property) (bright (insert_inc _ _ _)) t.val).symm

def projection (S : Shape C) :
    Diagram.NatMap (pieces A S) (Blocks.base (fun _ => repeats A)) where
  val x := ⟨fun t i => (read A S x i).app t,fun u t => funext fun i => (read A S x i).natural u t⟩
  natural f t := funext fun i => read_square A f i t

theorem all_at_top (t : (P.obj S).obj n) : (part A (top S)).has t := by
  rintro ⟨⟩ f g
  have e := Repetition.through (a := top S) (p := Theta.unit S)
    (d := Theta.unit S) (Increasing.ident _) (Theta.left _) f g
  exact (Nat.ne_of_lt (g.mem.1 0 1 (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_lt_succ 0)) e.symm).elim

def unmarked (S : Shape C) : Pasting.SimpIso ((Extension.diagram A S).obj (top S)) (P.obj S) :=
  ⟨(part A (top S)).incl,⟨fun t => ⟨_,all_at_top A t⟩,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
