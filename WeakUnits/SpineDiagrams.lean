module
public import WeakUnits.IntervalCoordinates

@[expose] public section

/-! # Restriction of Segal products along morphisms of intervals -/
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

def pushV (g : Step a b) (i : Vtx a) : Vtx b := ⟨i.val,next_contains g i.property⟩
def pushE (g : Step a b) (j : Col a) : Col b := ⟨j.val,next_crosses g j.property⟩

def jointRes (g : Step a b) : Map (joints A b).space (joints A a).space where
  app t := ⟨t.key,fun i => t.item (pushV g i),fun _ => t.fits _⟩
  natural _ _ := rfl

def arrowRes (P : Space W.step) (g : Step a b) :
    Map (P.obj (susp (F.obj b.val.src.2))) (P.obj (susp (F.obj a.val.src.2))) :=
  ((SpaceEdge P).pull F).act (parameter g) (allowed g)

def barRes (g : Step a b) : Map (bars A b).space (bars A a).space where
  app t := ⟨(jointRes A g).app t.key,fun j => (arrowRes P g).app (t.item (pushE g j)),
    fun j => (A.suspended.fixed (F.map (parameter g)) (F.keep (allowed g)) _).trans
      (t.fits (pushE g j))⟩
  natural u t := Record.ext rfl (fun j => (arrowRes P g).natural u (t.item (pushE g j)))

variable (F : Index V W) (S : Shape C)
def jointDiagram : Bar.Diagram (Intervals F S) where
  obj a := (joints A a).space
  res g := jointRes A g
  unit _ := rfl
  comp _ _ _ := rfl

def barDiagram : Bar.Diagram (Intervals F S) where
  obj a := (bars A a).space
  res g := barRes A g
  unit t := Record.ext rfl (fun j => ((SpaceEdge P).pull F).ident (t.item j))
  comp f g t := Record.ext rfl (fun j => ((SpaceEdge P).pull F).comp (parameter f) (parameter g)
    (allowed f) (allowed g) (t.item (pushE g (pushE f j))))

def jointBase : (jointDiagram A F S).Base Z := ⟨fun a => (joints A a).proj,fun _ _ => rfl⟩

def barBase : (barDiagram A F S).Base Z :=
  ⟨fun a => (bars A a).proj.thenMap (joints A a).proj,fun _ _ => rfl⟩

def forgetBars : Bar.Diagram.Base.Mor (barBase A F S) (jointBase A F S) :=
  ⟨⟨fun a => (bars A a).proj,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem forget_kan (h : ∀ t, Pasting.KanFibration (A.endpoint (F.obj t))) :
    Pasting.KanFibration (forgetBars A F S).induce.map :=
  (forgetBars A F S).kan fun _ => bars_kan A (h _)

end
end Rect
end Positive
end WeakUnits.Theta
