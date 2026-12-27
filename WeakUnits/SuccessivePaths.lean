module
public import WeakUnits.PathsStage
public import WeakUnits.PlanesStage
public import WeakUnits.VolumesStage

@[expose] public section

/-! # The prescribed ends at one height supply the required data at the next -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}

open CellLevel
namespace Span

def next₁ (P : Span B F) (q : (maps (height₀.source F) R.at₀).obj 1)
    (e : ∀ j, atEnd q j = P.ends₀ j) : LowerPath at₁ P R.at₁ where
  label j := (B.labelled j).stage₁
  path := q
  ends := by
    intro a j x s
    exact (congrArg (fun v : Section (height₀.source F) R.at₀ 0 => (v.val a).app s)
      (e j)).trans ((B.labelled j).on₀_pull (P.leg j) s)

def next₂ (P : Span B F) (q : (maps (height₁.source F) R.at₁).obj 1)
    (e : ∀ j, atEnd q j = P.ends₁ j) : LowerPath at₂ P R.at₂ where
  label j := (B.labelled j).stage₂
  path := q
  ends := by
    intro a j x s
    exact (congrArg (fun v : Section (height₁.source F) R.at₁ 0 => (v.val a).app s)
      (e j)).trans ((B.labelled j).on₁_pull (P.leg j) s)

def next₃ (P : Span B F) (q : (maps (height₂.source F) R.at₂).obj 1)
    (e : ∀ j, atEnd q j = P.ends₂ j) : LowerPath at₃ P R.at₃ where
  label j := (B.labelled j).stage₃
  path := q
  ends := by
    intro a j x s
    exact (congrArg (fun v : Section (height₂.source F) R.at₂ 0 => (v.val a).app s)
      (e j)).trans ((B.labelled j).on₂_pull (P.leg j) s)

def next₄ (P : Span B F) (q : (maps (height₃.source F) R.at₃).obj 1)
    (e : ∀ j, atEnd q j = P.ends₃ j) : LowerPath at₄ P R where
  label j := (B.labelled j).stage₄
  path := q
  ends := by
    intro a j x s
    exact (congrArg (fun v : Section (height₃.source F) R.at₃ 0 => (v.val a).app s)
      (e j)).trans ((B.labelled j).on₃_pull (P.leg j) s)

end Span

end
end WeakUnits.Theta.Indexed
