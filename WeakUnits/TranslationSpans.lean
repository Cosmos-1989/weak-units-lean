module
public import WeakUnits.StrictProductUnits

@[expose] public section

/-! # Both strict legs in the spans representing left and right translation -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d} {T : Signature C d}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower 4 A.next n} {h : d < 4} {x : A.X a} {e : d+1+n ≤ 4}
    {q : U.layer.X (bd x x)}

open Tower.Tensor
abbrev wall (S : Signature B d) (a : B) := Slice.atWall S a
abbrev root (d : Nat) := FaceMap.ident (Slice.signature (directions := 4) d)

structure Span (X : Tower 4 S n) (a : B) where
  dom : Tower 4 (Slice.signature d) n
  projection : Strict (wall S a) dom X
  action : Strict (wall S a) dom X

def Span.Regular {X : Tower 4 S n} {a : B} (u : Span X a) : Prop :=
  Cellular u.dom ∧ u.projection.FibreCover ∧
  u.projection.preservesCells ∧ u.projection.cellDK ∧ u.action.preservesCells

def Span.Equivalence {X : Tower 4 S n} {a : B} (u : Span X a) : Prop :=
  u.Regular ∧ u.action.cellDK

theorem leftOp (h : d < 4) (x y : A.X a) :
    Operation ⟨d,h⟩ ((root (d+1)).seq (wall A.next (bd x x))) (wall A.next (bd x y))
      (wall A.next (bd x y)) :=
  ⟨fun _ => high h x x y,fun v => False.elim v⟩

def leftSpan (h : d < 4) (t : Choice e U q) (y : A.X a) : Span U (bd x y) where
  dom := (product (root (d+1)) (wall A.next (bd x y)) (point _ _ e) U).obj
  projection := (product _ _ _ _).snd
  action := left t.map (leftOp h x y)

theorem left_regular (r : Cellular U) (g : ClosedAt h U a) (t : Choice e U q)
    (y : A.X a) : (leftSpan h t y).Regular := by
  have s := point_filled _ _ e
  have p := snd_cover U s (wall A.next (bd x y)) (root (d+1))
  exact ⟨left_product _ _ r s,p,p.preserves,p.dk ((cellular_iff _).mp r),
    left_preserves (o := leftOp h x y) (fun _ => g x x y) s t.preserves⟩

theorem left_translation (h : d < 4) (t : Choice e U q) (y : A.X a) :
    (leftSpan h t y).action.cellDK ↔ leftDK t.map (b := ()) (high h x x y) :=
  (left_test t.map (leftOp h x y)).trans ⟨fun k => k (),fun k _ => k⟩

theorem rightOp (h : d < 4) (x y : A.X a) :
    Operation ⟨d,h⟩ (wall A.next (bd y x)) ((root (d+1)).seq (wall A.next (bd x x)))
      (wall A.next (bd y x)) :=
  ⟨fun _ => high h y x x,fun v => False.elim v⟩

def rightSpan (h : d < 4) (t : Choice e U q) (y : A.X a) : Span U (bd y x) where
  dom := (product (wall A.next (bd y x)) (root (d+1)) U (point _ _ e)).obj
  projection := (product _ _ _ _).fst
  action := right t.map (rightOp h x y)

theorem right_regular (r : Cellular U) (g : ClosedAt h U a) (t : Choice e U q)
    (y : A.X a) : (rightSpan h t y).Regular := by
  have s := point_filled _ _ e
  have p := fst_cover U s (wall A.next (bd y x)) (root (d+1))
  exact ⟨right_product _ _ r s,p,p.preserves,p.dk ((cellular_iff _).mp r),
    right_preserves (o := rightOp h x y) (fun _ => g y x x) s t.preserves⟩

theorem right_translation (h : d < 4) (t : Choice e U q) (y : A.X a) :
    (rightSpan h t y).action.cellDK ↔ rightDK t.map (b := ()) (high h y x x) :=
  (right_test t.map (rightOp h x y)).trans ⟨fun k => k (),fun k _ => k⟩

end
end WeakUnits.Cells.Native.J
