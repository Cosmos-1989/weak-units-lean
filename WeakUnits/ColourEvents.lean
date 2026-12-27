module
public import WeakUnits.ProductNames

@[expose] public section

/-! # Reading marked swaps in a computad with coloured three-generators -/

namespace WeakUnits.Rewriting.Marked.Colour
open Cube Axis

variable {P : Rules} {Z : Three P} {I J K L : Type} {a b c u : Cell3 Z} {d : Axis}
    {p : Script Z I} {q : Script Z J} {r : Script Z K} {s : Script Z L}

/-- Give each three-generator one copy per colour, preserving both full sides. -/
def copy (Z : Three P) (I : Type) : Three P where
  shape := Z.arity (Prod.snd : I × Z.shape.Box → _)
  side b := Z.entry Prod.snd (fun _ => b)
  full b := Z.complete _ (fun _ => b)

def forget (C : Cube (copy Z I) J) : Cube Z J := ⟨fun j => (C.rule j).2,C.ctx⟩

def readOne (a : Action (copy Z I)) : I × Action Z := ((a.rule ()).1,forget a)

def paintOne (x : I × Action Z) : Action (copy Z I) := ⟨fun k => (x.1, x.2.rule k),x.2.ctx⟩

def readBack (l : Steps3 (copy Z I)) : Script Z I := l.map readOne
def paint (p : Script Z I) : Steps3 (copy Z I) := p.map paintOne

@[simp] theorem readBack_paint (p : Script Z I) : readBack (paint p) = p := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

theorem side (v : I × Action Z) (b : Bool) : (paintOne v).atSide b = v.2.atSide b := rfl

theorem run {x y : Cell P} (h : Run3 x (plain p) y) :
    Run3 x (paint p) y := by
  induction p generalizing x with
  | nil => cases h; exact .nil _
  | cons v _ ih =>
    obtain ⟨e,h⟩ := Run3.cons_iff.mp h
    exact .cons (e.trans (side v false).symm) (ih h)

theorem move {l k : Steps3 (copy Z I)} (h : Shift l k) : Move (readBack l) (readBack k) := by
  induction h with
  | later a _ ih => exact .later (readOne a) ih
  | first l a =>
    obtain ⟨S,rfl,rfl,rfl,rfl⟩ := a
    exact .first (S.rule false).1 (S.rule true).1 (readBack l)
      ⟨forget S,rfl,rfl,rfl,rfl⟩

theorem recover {l k : Steps3 (copy Z I)} (h : Exchange3 l k) :
    Reach (readBack l) (readBack k) := by
  induction h with
  | refl => exact .refl _
  | step g _ ih => exact (Reach.step (move g)).trans ih

theorem reflect {t : Script Z I} (h : Exchange3 (paint p) (paint t)) :
    Reach p t := by simpa only [readBack_paint] using recover h

def paintCube (C : Cube Z J) (f : J → I) : Cube (copy Z I) J :=
  ⟨fun j => (f j, C.rule j), C.ctx⟩

theorem shift {t : Script Z I} (h : Move p t) : Shift (paint p) (paint t) := by
  induction h with
  | later a _ ih => exact .later (paintOne a) ih
  | first i j l g =>
    obtain ⟨S,rfl,rfl,rfl,rfl⟩ := g
    exact .first (paint l) ⟨paintCube S (duo i j),rfl,rfl,rfl,rfl⟩

theorem swap_iff {t : Script Z I} :
    Exchange3 (paint p) (paint t) ↔ Reach p t := by
  refine ⟨reflect,?_⟩
  rintro ⟨_,u⟩
  induction u with
  | done => exact .refl _
  | next g _ _ ih => exact .step (shift g) ih

end WeakUnits.Rewriting.Marked.Colour
