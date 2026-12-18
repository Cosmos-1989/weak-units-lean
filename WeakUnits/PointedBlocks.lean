module
public import WeakUnits.RepetitionBlocks

@[expose] public section

/-! # Evaluation of a coherent system of rays with one distinguished block -/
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
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

variable (i : I)

abbrev chosen := (vertices i).elements
abbrev start : (chosen i).Obj := ⟨origin I, (0 : Vtx 0)⟩

def increase : Ordinary.Fun (chosen i) (chosen i) where
  obj x := ⟨(expand I).obj x.1,atVertex (Rect.shift _) x.2⟩
  map f := ⟨(expand I).map f.val,congrArg (atVertex (Rect.shift _)) f.property⟩
  one x := Subtype.ext ((expand I).one x.1)
  mul f g := Subtype.ext ((expand I).mul f.val g.val)

def previous : Change (ident (chosen i)) (increase i) where
  val x := ⟨(includeAll I).val x.1,rfl⟩
  natural _ := rfl

open Classical in
def selected (x : (chosen i).Obj) (j : I) : Vtx (x.1 j + 1) :=
  if h : i = j then atVertex (Rect.shift _) (h ▸ (show Vtx (x.1 i) from x.2)) else 0

theorem marked (x : (chosen i).Obj) : selected i x i = atVertex (Rect.shift _) x.2 := by
  unfold selected
  rw [dite_eq_left rfl]

theorem relation {x y : (chosen i).Obj} (f : (chosen i).Hom x y) (j : I) :
    selected i y j = atVertex (Rect.suc (f.val j).val) (selected i x j) := by
  by_cases h : i = j
  · subst j
    rw [marked,marked]
    exact congrArg (atVertex (Rect.shift _)) f.property.symm
  unfold selected
  rw [dite_eq_right h,dite_eq_right h]
  rfl

def anchor : Change (Diagram.constant (chosen i) (start i)) (increase i) where
  val x := ⟨fun j => pick (selected i x j),marked i x⟩
  natural f := Subtype.ext (funext fun j => Subtype.ext (Arrow.ext fun _ _ =>
    congrArg Fin.val (relation i f j)))

theorem rays (k : KanObject K) : HEquiv ((vertices i).look K (origin I) (0 : Vtx 0)) :=
  (vertices i).evaluation _ _ (previous i) (anchor i) k


end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
