module
public import WeakUnits.RepeatChains

@[expose] public section

/-! # The fixed-vertex inclusions into a padded shape -/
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
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

def atPoint (S : Shape C) (i : Vtx S.len) := vertex S i.val (Nat.le_of_lt_succ i.isLt)

def constant (S : Shape C) (i : Vtx S.len) (m : Nat) :=
  mul ((wreath C).last (horizontal C m)) (atPoint S i)

theorem inCell (S : Shape C) (x : Vtx S.len → Nat) (i : Vtx S.len) :
    ∃ u : Hom (horizontal C (x i)) (Blocks.cell S x),
      u.outer = place x i ∧ mul u (Blocks.project S x) = constant S i (x i) := by
  apply (Blocks.padded S x).cartesian
  exact (congrArg (Arrow.comp _) (Blocks.outer_project S x)).trans
    (Ordinal.by_vtx fun v => Blocks.block x i v)

def insert (S : Shape C) (x : Vtx S.len → Nat) (i : Vtx S.len) := (inCell S x i).choose

theorem insert_outer (S : Shape C) (x : Vtx S.len → Nat) (i : Vtx S.len) :
    (insert S x i).outer = place x i := (inCell S x i).choose_spec.1

theorem insert_inc (S : Shape C) (x : Vtx S.len → Nat) (i : Vtx S.len) :
    Increasing (insert S x i).outer :=
  (insert_outer S x i).symm ▸ Blocks.place_inc x i

theorem insert_proj (S : Shape C) (x : Vtx S.len → Nat) (i : Vtx S.len) :
    mul (insert S x i) (Blocks.project S x) = constant S i (x i) :=
  (inCell S x i).choose_spec.2

theorem comp_constant (i : Vtx S.len) (m : Nat) (u : Hom D (horizontal C m)) :
    mul u (constant S i m) = mul ((wreath C).last D) (atPoint S i) :=
  (Theta.assoc _ _ _).symm.trans
    (congrArg (fun v => mul v (atPoint S i)) ((wreath C).unique _))

theorem insertion_square (f : Blocks.arrows x y) (i : Vtx S.len) :
    mul (insert S x i) (leg (grow S f)) =
      mul (Theta.lift (horizontal C (x i)) (f i).val) (insert S y i) := by
  apply (Blocks.padded S y).cancel
  · change (insert S x i).outer.comp (leg (grow S f)).outer = (f i).val.comp (insert S y i).outer
    erw [insert_outer,insert_outer,Blocks.outer_grow S f]
    exact Blocks.place_comp f i
  have e : mul (leg (grow S f)) (Blocks.project S y) = Blocks.project S x := (grow S f).comm
  erw [Theta.assoc,Theta.assoc,e,insert_proj,insert_proj]
  exact (comp_constant i _ _).symm

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
