module
public import WeakUnits.ThickenedShapes

@[expose] public section

/-! # Purity under replacement of each top position by one higher globe -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Thicken
open Collapse.Wreath

def level : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 0
  | n+1, d+1 => (level n d)+1

theorem height_of_leaf (n) (x : (theta n).Obj) (d) (h : maximal (n+1) ((raise n).obj x) d) :
    ∃ j, maximal n x j ∧ d = level n j := by
  induction n generalizing d with
  | zero =>
    refine ⟨0,rfl,?_⟩
    rcases h with ⟨l,_⟩|⟨i,j,u,rfl⟩
    · exact (Nat.one_ne_zero l).elim
    exact congrArg Nat.succ u
  | succ n ih =>
    rcases h with ⟨l,rfl⟩|⟨i,j,u,rfl⟩
    · exact ⟨0,.inl ⟨l,rfl⟩,rfl⟩
    obtain ⟨a,b,rfl⟩ := ih (Shape.slot x i) j u
    exact ⟨a+1,.inr ⟨i,a,b,rfl⟩,rfl⟩

theorem preserves (n) (x : (theta n).Obj) (h : Pure n x) :
    Pure (n+1) ((raise n).obj x) := by
  obtain ⟨d,l⟩ := h
  refine ⟨level n d,fun j k => ?_⟩
  obtain ⟨a,b,rfl⟩ := height_of_leaf n x j k
  exact congrArg (level n) (l a b)

def index (n) : Index (arrows n) (arrows (n+1)) where
  obj x := ⟨_,preserves n x.val x.property⟩
  map f := (raise n).map f
  ident _ := (raise n).ident _
  comp f g := (raise n).comp f g
  keep h := positive n _ h

def side (i : Bool) (n) (x : (cat n).Obj) :
    (siteCat (n+1)).hom (some ((Lower.included n).obj x)) (some ((index n).obj x)) :=
  ⟨(front i n).val x.val,embedded i n x.val⟩

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
