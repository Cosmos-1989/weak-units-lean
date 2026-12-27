module
public import WeakUnits.FourCellLevels

@[expose] public section

/-! # All pairs of strict cells with a path over a chosen lower path -/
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

/-- A path on the whole lower nerve of a strict span. Only the specified
    comparisons in the next dimension enter the new generator condition. -/
structure LowerPath (L : CellLevel n) (P : Span B F) (T : Target J (siteCat (n+1))) where
  label : ∀ j, (maps (L.hi.source (B.side j)) T).obj 0
  path : (maps (L.lo.source F) T.lower).obj 1
  ends : ∀ a j {x : Augmented.Shape (region n)} (s : (L.lo.nerve (D a)).obj (some x)),
    atEnd (X := (T.obj a).obj (up x)) ((path.val a).app s) j =
      ((label j).val a).app ((L.rim.coord _).inc ((L.lo.map ((P.leg j).val a)).app s))

namespace LowerPath
variable (h : LowerPath L P T)

abbrev wall (P : Span B F) (L : CellLevel n) (w : L.wall (D a)) (j : Fin 2) :=
  (L.base ((P.leg j).val a)).map w

abbrev Actual (P : Span B F) (L : CellLevel n) (w : L.wall (D a)) (j : Fin 2) :=
  (L.layer (B.obj j a)).X (wall P L w j)

def read (a : J.Obj) (j : Fin 2) (s : Total (L.layer (B.obj j a))) :
    ((T.obj a).obj (peak (n+1))).obj 0 :=
  ((h.label j).val a).app (L.disk s)

def value (w : L.wall (D a)) (j : Fin 2) (x : Actual P L w j) :=
  h.read a j ⟨_,x⟩

def trace (w : L.wall (D a)) (i : Bool) : ((T.obj a).obj (up (topShape n))).obj 1 :=
  (h.path.val a).app (L.side w i)

theorem restrict_value (w : L.wall (D a)) (j : Fin 2) (x : Actual P L w j) (i) :
    ((T.obj a).act (L.rim.sides.face i)).app (h.value w j x) = atEnd (h.trace w i) j := by
  let f := (P.leg j).val a
  refine (((h.label j).val a).natural (L.rim.sides.face i) (L.disk ⟨_,x⟩)).symm.trans ?_
  refine Eq.trans ?_ (h.ends a j (L.side w i)).symm
  apply congrArg ((h.label j).val a).app
  exact (L.face ⟨_,x⟩ i).trans (congrArg (L.rim.coord _).inc (L.onSide f w i).symm)

structure Generator (h : LowerPath L P T) (a : J.Obj) (w : L.wall (D a)) where
  cell : ∀ j, Actual P L w j
  edge : ((T.obj a).obj (peak (n+1))).obj 1
  ends : ∀ j, atEnd edge j = h.value w j (cell j)
  sides : ∀ i, ((T.obj a).act (L.rim.sides.face i)).app edge = h.trace w i

namespace Generator
variable {h} {w : L.wall (D a)}

abbrev entry (s : Generator h a w) (j : Fin 2) : Total (L.layer (B.obj j a)) :=
  ⟨_,s.cell j⟩

theorem ext {s t : Generator h a w} (e : ∀ j, s.entry j = t.entry j)
    (f : s.edge = t.edge) : s = t := by
  have v : s.cell = t.cell := funext fun j => eq_of_heq (Sigma.mk.inj (e j)).2
  cases s
  cases t
  cases v
  cases f
  rfl
end Generator

end LowerPath

end
end WeakUnits.Theta.Indexed
