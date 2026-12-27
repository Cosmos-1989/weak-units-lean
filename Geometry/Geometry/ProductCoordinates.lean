module
public import Geometry.ProductSimplex
public import WeakUnits.TamFullView

@[expose] public section

/-! # Strict isomorphisms of index categories and their presheaf categories -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Tamsamani

def Axis (n : ℕ) := Shape n

instance (n : ℕ) : SmallCategory (Axis n) where
  Hom p q := Op (n := n) p q
  id p := Op.ident (n := n) p
  comp f g := Op.comp (n := n) f g
  id_comp := Op.id_comp
  comp_id := Op.comp_id
  assoc := Op.assoc

def coordinates (n : ℕ) : Axis n ⥤ Index n where
  obj := Coordinates.idx (n := n)
  map := Coordinates.op (n := n)
  map_id := Coordinates.op_ident
  map_comp := Coordinates.op_comp

theorem op_one {p q : Shape n} {f g : Op p q} (h : Coordinates.op f = Coordinates.op g) :
    f = g := by
  induction n with
  | zero => cases f; cases g; rfl
  | succ n ih =>
    have e : Coordinates.ordinal f.1 = Coordinates.ordinal g.1 := congrArg Prod.fst h
    exact Prod.ext (congrArg Coordinates.simplex e) (ih (congrArg Prod.snd h))

instance (n : ℕ) : (coordinates n).IsIso where
  bijective_obj := ⟨fun _ _ => Coordinates.idx_one,Coordinates.idx_surj⟩
  faithful := ⟨fun {_ _ _ _} => op_one⟩
  full := ⟨fun {_ _} => Coordinates.op_surj⟩

def reindex {I J : Type} [SmallCategory I] [SmallCategory J]
    (e : IsoCat I J) (D : Type 1) [Category.{0} D] : IsoCat (Jᵒᵖ ⥤ D) (Iᵒᵖ ⥤ D) where
  functor := (Functor.whiskeringLeft _ _ D).obj e.functor.op
  inverse := (Functor.whiskeringLeft _ _ D).obj e.inverse.op
  unit_eq := congrArg (fun f : J ⥤ J => (Functor.whiskeringLeft _ _ D).obj f.op) e.counit_eq.symm
  counit_eq := congrArg (fun f : I ⥤ I => (Functor.whiskeringLeft _ _ D).obj f.op) e.unit_eq.symm

def simplexProduct (n : ℕ) : IsoCat (Axis n) (Grid n) :=
  (coordinates n ⋙ index n).asIsomorphism

abbrev Sets (n : ℕ) := (Grid n)ᵒᵖ ⥤ Type
abbrev Diagrams (n : ℕ) := (Grid n)ᵒᵖ ⥤ SSet.{0}
abbrev Rows (n : ℕ) := (Axis n)ᵒᵖ ⥤ Type

def rows (n : ℕ) : IsoCat (Sets n) (Rows n) := reindex (simplexProduct n) (Type 0)

def diagrams (n : ℕ) : IsoCat (Diagrams n) (Sites.Full (product n)) :=
  reindex (index n).asIsomorphism SSet.{0}

end
end WeakUnits.Geometry.Multi
