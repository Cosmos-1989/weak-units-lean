module
public import WeakUnits.JointRetraction
public import WeakUnits.EdgeLimit

@[expose] public section

/-! # Coherent edge families with a common list of vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

open Pasting (Over)
open Pasting.Over.Fields Boundary
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z)

open Bar (nerve)
variable {A} {N : Nat}

theorem edge_persists : Bar.Persistent (Intervals F S) (crosses j) := fun g h => next_crosses g h

def focusEdge (p : Bar.String (Intervals F S) m) (j : Col p.first) :
    Bar.String (AtEdge F (S := S) j.val) m := p.focus edge_persists j.property

def edgeBase (A : Boundary P Z) (F : Index V W) {S : Shape C} (j : Fin S.len) :=
  (A.suspended.over F (S.slot j)).reindex (takeEdge F j)

def families (A : Boundary P Z) (F : Index V W) (S : Shape C) : Over (A.key S.len).space :=
  Pasting.Over.Fields.product (A.adjacent S.len) (fun j => (edgeBase A F (S := S) j).limit)

def assembled (A : Boundary P Z) (F : Index V W) (S : Shape C) : Over Z :=
  (families A F S).total (A.key S.len).proj

theorem assemble_at (t : (families A F S).space.obj n) (p : Bar.String (Intervals F S) m)
    (u : Arrow m n) (j : Col p.first) :
    (A.endpoint _).app ((t.item j.val).cone.val (focusEdge p j) u) =
      (tips A j).app (((constantJoints A F S).map.app t.key).cone.val p u) :=
  ((t.item j.val).constant (focusEdge p j) u).trans (congrArg (A.ends.act u) (t.fits j.val))

def combine (A : Boundary P Z) (F : Index V W) (S : Shape C) :
    Over.Hom (assembled A F S) (barBase A F S).limit where
  map :=
    { app := fun t => ⟨t.key.key,
        ⟨fun p u => ⟨((constantJoints A F S).map.app t.key).cone.val p u,
          fun j => (t.item j.val).cone.val (focusEdge p j) u,assemble_at t p u⟩,
        fun v p u => Record.ext (((constantJoints A F S).map.app t.key).cone.natural v p u)
          (fun j => (t.item j.val).cone.natural v (focusEdge p j) u)⟩,fun _ _ => rfl⟩
      natural := fun v t => Bar.Diagram.Base.Section.ext rfl (Bar.Cone.ext fun _ u =>
        Record.ext (Record.ext (Z.comp u v _) (fun i => (tip P).comp u v (t.key.item i.val)))
          (fun _ => rfl)) }
  base _ := rfl

theorem combine_joints (t : (families A F S).space.obj n) :
    (forgetBars A F S).induce.map.app ((combine A F S).map.app t) =
      (constantJoints A F S).map.app t.key := rfl

end
end Rect
end Positive
end WeakUnits.Theta
