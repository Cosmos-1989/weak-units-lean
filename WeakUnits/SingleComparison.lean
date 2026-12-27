module
public import WeakUnits.RecognizeAcrossSpan

@[expose] public section

/-! # Comparison at one index without any diagram data -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

namespace SingleIndex
variable {C : Cat} {Y : Pre C} {X : Pre (theta 4)}

def index : Category.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  one _ := ()
  mul _ _ := ()
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def constant (Y : Pre C) : Target index C where
  obj _ := Y
  res _ := Transform.id _
  one _ := rfl
  mul _ _ _ := rfl

theorem injective (k : InjectiveFibrant Y) : Injective (constant Y) := by
  intro R S i hi e f
  obtain ⟨l,u⟩ := k (i.val ()) (hi ()) (e ()) (f.val ())
  let g : Change S (constant Y) :=
    ⟨fun _ => l,fun {_ _ x _} _ s => congrArg (l.val x).app (S.one s)⟩
  refine ⟨g,?_⟩
  intro a x n s
  exact congrArg (fun t : Transform (R.obj ()) Y => (t.val x).app s) u

def common (u : Presents X Z) (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X) :
    Common (constant Z) :=
  Common.of_injective (injective u.fibrant) (fun _ => X) (fun _ => u) (fun _ => k) (fun _ => z)

def action (A : Four.{0}) : StrictAction (J := index) (fun _ => A) where
  res _ := StrictMap.ident _
  one _ := rfl
  mul _ _ := rfl

def fixed (v : AtThree.FullLabels A Z) : Labelled (action A) (constant Z) :=
  ⟨⟨fun _ => v,fun _ s => congrArg v.app (Levels.ident₄ s)⟩⟩

structure Chart (Z : Pre (siteCat 4)) where
  obj : Four.{0}
  label : AtThree.FullLabels obj Z
  valid : ComponentComparison label

def sides (s t : Chart Z) : Sides (constant Z) :=
  let w : Fin 2 → Chart Z := Fin.cases s (Fin.cases t (fun i => Fin.elim0 i))
  ⟨fun j _ => (w j).obj,fun j => action (w j).obj,fun j => fixed (w j).label⟩

theorem comparison (s t : Chart Z) : (sides s t).Comparison := by
  let w : Fin 2 → Chart Z := Fin.cases s (Fin.cases t (fun i => Fin.elim0 i))
  have b (j) := componentComparison_iff.mp (w j).valid
  exact ⟨⟨fun _ j => (b j).objects,fun j _ => (b j).arrows,fun j _ => (b j).middle⟩,
    fun j _ => (b j).top,fun j _ => (b j).separates⟩

theorem transport (u : Presents X Z) (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
    (s t : Chart Z) (h : Recognizes t.label) : Recognizes s.label :=
  Sides.transfer (a := ()) (common u k z) (comparison s t) h

end SingleIndex

end
end WeakUnits.Theta.Indexed
