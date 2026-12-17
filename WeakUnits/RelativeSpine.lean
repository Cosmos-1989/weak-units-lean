module
public import WeakUnits.RelativeSuspension
public import WeakUnits.FibreProduct

@[expose] public section

/-! # A relative Segal map with one shared vertex at each joint -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (Over)
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z) {S R : Shape C}

open Pasting.Over.Fields
open Support.Ordinal

theorem column_mem (W : Wide C) (S : Shape C) (j : Fin S.len) :
    W.step.has (column S j) := by
  refine ⟨Rect.increasing (fun _ _ => rfl),?_⟩
  intro i k u
  obtain rfl := edge_unique j u
  exact W.unit _

def vertices (A : Boundary P Z) (I : Type) : Over Z :=
  product (fun _ : I => Pasting.identity Z) (fun _ => A.level (pt C))

def endpoints {I : Type} (i j : I) : Map (A.vertices I).space A.ends where
  app t := ⟨t.key,t.item i,t.item j,t.fits i,t.fits j⟩
  natural _ _ := rfl

def key (m : Nat) := A.vertices (Fin (m+1))

def adjacent (m) (j : Fin m) : Map (A.key m).space A.ends :=
  A.endpoints j.castSucc j.succ

def spans (S : Shape C) : Over Z :=
  (product (A.adjacent S.len) (fun j => A.suspended.level (S.slot j))).total (A.key S.len).proj

def atPoint (P : Space W.step) (S : Shape C) (i : Fin (S.len+1)) : Map (P.obj S) (tip P) :=
  P.act (vertex S i.val (Nat.le_of_lt_succ i.isLt)) (vertex_mem W _ _)

def atColumn (P : Space W.step) (S : Shape C) (j : Fin S.len) :
    Map (P.obj S) (P.obj (susp (S.slot j))) := P.act (column S j) (column_mem W S j)

def points (S : Shape C) : Over.Hom (A.level S) (A.key S.len) where
  map :=
    { app := fun t => ⟨(A.proj S).app t,fun i => (atPoint P S i).app t,
        fun _ => A.fixed _ _ _⟩
      natural := fun u t => Record.ext ((A.proj S).natural u t) fun i => (atPoint P S i).natural u t }
  base _ := rfl

theorem meeting (t : (P.obj S).obj n) (j : Fin S.len) :
    (A.endpoint _).app ((atColumn P S j).app t) =
      (A.adjacent S.len j).app ((A.points S).map.app t) := by
  apply Pair.ext
  · exact (P.comp (Strings.source _) (column S j) (vertex_mem W _ _) (column_mem W _ _) t).trans
      (by apply action; exact edge_left j _)
  exact (P.comp (target _) (column S j) (vertex_mem W _ _) (column_mem W _ _) t).trans
    (by apply action; exact edge_right j _)

def spine (S : Shape C) : Over.Hom (A.level S) (A.spans S) where
  map :=
    { app := fun t => ⟨(A.points S).map.app t,fun j => (atColumn P S j).app t,A.meeting t⟩
      natural := fun u t => Record.ext ((A.points S).map.natural u t)
        fun j => (atColumn P S j).natural u t }
  base _ := rfl

def Spinal (S : Shape C) : Prop := Pasting.TrivialFibration (A.spine S).map

end
end Boundary
end Positive
end WeakUnits.Theta
