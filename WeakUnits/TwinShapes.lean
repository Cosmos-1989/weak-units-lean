module
public import WeakUnits.FixedSieve

@[expose] public section

/-! # The doubled globe and the two simultaneous boundary inclusions -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Twin
noncomputable section
open Pasting.Arc (atEnd Still)
open Boundary (under)
variable {S : Support C} {Z : Simp} {X : Pre (wreath C)}
  {A : Boundary (restrict W.step X) Z} {R : Shape C}

abbrev panel (x : C.Obj) := rep x 2
abbrev bothCols (f : C.hom x y) := expandMap f 2

theorem col_square (f : C.hom x y) (j : Fin 2) :
    mul (up f) (column (panel y) j) = mul (column (panel x) j) (bothCols f) :=
  (up_column _ f).trans (repeat_column _ _).symm

theorem out_square (f : C.hom x y) :
    mul (up f) (leg y .out) = mul (leg x .out) (bothCols f) := by
  let a := Strings.endpoints (n := 2) 0 2 (Nat.zero_le _) (Nat.le_refl _)
  refine (Rect.block_mul (Arrow.ident 1) a f (C.unit y)).symm.trans ?_
  refine Eq.trans ?_ (Rect.block_mul a (Arrow.ident 2) (C.unit x) f)
  rw [C.right,C.left]
  rfl

theorem col_split (s : C.hom x y) (r : C.hom y x) (e : C.mul s r = C.unit x) :
    mul (bothCols s) (bothCols r) = unit (panel x) := by
  refine (Rect.block_mul (Arrow.ident 2) (Arrow.ident 2) s r).symm.trans ?_
  rw [e]
  exact Rect.block_unit 2 x

theorem square_split (s : C.hom x y) (r : C.hom y x) (e : C.mul s r = C.unit x) :
    mul (up s) (up r) = unit (susp x) :=
  (up_mul s r).trans ((congrArg up e).trans (up_unit _))

def fixed (s : Bool → C.hom x y) : Part (yo (C := wreath C) (panel y)) where
  has f := ∃ i, ∃ a, mul a (bothCols (s i)) = f
  stable := by
    rintro _ _ g _ ⟨i,a,rfl⟩
    exact ⟨i,mul g a,assoc _ _ _⟩

theorem supported {s : Bool → C.hom x y} (h : ∀ i, S.inert (s i)) :
    S.wreathSystem.Supported (fixed s) := by
  let D := S.wreathSystem
  rintro R _ ⟨i,a,rfl⟩
  have j : D.inert (bothCols (s i)) := ⟨fun j _ => (Nat.zero_add j).symm,fun _ _ _ => h i⟩
  obtain ⟨b,_,_,e,_⟩ := D.least (D.spec (mul a _)).1 (D.spec (mul a _)).2.1 j
    (D.spec (mul a (bothCols (s i)))).2.2
  exact ⟨i,b,e⟩

theorem every_vertex (s : Bool → C.hom x y) (f : Hom (pt C) (panel y)) : (fixed s).has f :=
  ⟨false,vertex (panel x) f.outer.first (f.outer.bound _ _),point_one rfl⟩
end
end Twin
end Positive
end WeakUnits.Theta
