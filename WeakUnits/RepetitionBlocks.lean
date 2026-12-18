module
public import WeakUnits.OrdinalProduct
public import WeakUnits.AxisCone
public import WeakUnits.OrdinalVertices
public import WeakUnits.PointwiseCones
public import WeakUnits.CartesianEvaluation

@[expose] public section

/-! # Blocks of repeats and their marked vertices -/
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

def cat (I : Type) : Ordinary.Category.{0,0} where
  Obj := I → Nat
  Hom x y := ∀ i, ord.Hom (x i) (y i)
  one x i := ord.one (x i)
  mul f g i := ord.mul (f i) (g i)
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def coord (i : I) : Ordinary.Fun (cat I) ord where
  obj x := x i
  map f := f i
  one _ := rfl
  mul _ _ := rfl

def origin (I : Type) : (cat I).Obj := fun _ => 0

def pick (v : Vtx n) : ord.Hom (0 : Nat) n :=
  ⟨Arrow.pick v,Increasing.of_hits fun i => Fin.elim0 i⟩

def add : Ordinary.Fun ord ord where
  obj n := Nat.succ n
  map f := ⟨_,Rect.suc_inc f.property⟩
  one _ := Subtype.ext (Rect.suc_ident _)
  mul f g := Subtype.ext (Rect.suc_comp f.val g.val)

def up : Change (ident ord) add :=
  ⟨fun n => ⟨Rect.shift n,fun _ _ _ _ h => Nat.succ_lt_succ h⟩,fun _ => rfl⟩

def expand (I : Type) : Ordinary.Fun (cat I) (cat I) where
  obj x i := add.obj (x i)
  map f i := add.map (f i)
  one x := funext fun i => add.one (x i)
  mul f g := funext fun i => add.mul (f i) (g i)

def includeAll (I : Type) : Change (ident (cat I)) (expand I) :=
  ⟨fun _ _ => up.val _,fun _ => rfl⟩

def tip (I : Type) : Change (Diagram.constant (cat I) (origin I)) (expand I) :=
  ⟨fun _ _ => pick 0,fun _ => rfl⟩

def vertices (i : I) : Diagram.Points (cat I) where
  obj x := Vtx (x i)
  act f v := atVertex (f i).val v
  one _ := rfl
  mul _ _ _ := rfl


end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
