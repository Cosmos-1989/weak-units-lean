module
public import WeakUnits.StringValues

@[expose] public section

/-! # The diagram of strict fibres on strings of objects -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}

namespace Bundle

abbrev objects (M : Bundle C) : Simp := M.parameter.val

def pull (M : Bundle C) (u : Arrow m n) (a : C.hom x y)
    (z : Points (objects M) n 0) :
    Map (Pasting.Arc.fibre (M.proj.val (n,y)) z).toSimp
      (Pasting.Arc.fibre (M.proj.val (m,x)) (z ∘ atV u)).toSimp :=
  Pasting.Over.map _ _ (f := M.space.act (x := (m,x)) (y := (n,y)) (u,a))
    (g := select (objects M) u) (fun t => M.proj.natural (x := (m,x)) (y := (n,y)) (u,a) t) rfl

def fibre (M : Bundle C) (z : Points (objects M) n 0) : Pre C where
  obj x := (Pasting.Arc.fibre (M.proj.val (n,x)) z).toSimp
  act a := pull M (Arrow.ident n) a z
  ident {x _} t := Subtype.ext (M.space.ident (x := (n,x)) (Subtype.val t))
  comp {x y w _} a b t := Subtype.ext
    (M.space.comp (x := (n,x)) (y := (n,y)) (z := (n,w))
      (Arrow.ident n,a) (Arrow.ident n,b) (Subtype.val t))

def move (M : Bundle C) (u : Arrow m n) (z : Points (objects M) n 0) :
    Transform (fibre M z) (fibre M (z ∘ atV u)) where
  val x := pull M u (C.unit x) z
  natural {x y _} a t := by
    apply Subtype.ext
    refine (M.space.comp (x := (m,x)) (y := (n,x)) (z := (n,y))
      (u,C.unit x) (Arrow.ident n,a) (Subtype.val t)).trans ?_
    refine Eq.trans ?_ (M.space.comp (x := (m,x)) (y := (m,y)) (z := (n,y))
      (Arrow.ident m,a) (u,C.unit y) (Subtype.val t)).symm
    exact congrArg (fun b => (M.space.act (x := (m,x)) (y := (n,y)) b).app (Subtype.val t))
      (Prod.ext rfl ((C.left a).trans (C.right a).symm))

def rows (M : Bundle C) : Rows C ((objects M).obj 0) where
  obj := fibre M
  kan {n} z x := Pasting.Over.kan _ (M.kan (n,x)) z
  res := move M
  ident {n} z := Transform.ext fun x _ t =>
    Subtype.ext (M.space.ident (x := (n,x)) (Subtype.val t))
  comp {p m n} u v z := by
    apply Transform.ext
    intro x k t
    apply Subtype.ext
    exact (M.space.comp (x := (p,x)) (y := (m,x)) (z := (n,x))
      (u,C.unit x) (v,C.unit x) (Subtype.val t)).trans
      (congrArg (fun a => (M.space.act (x := (p,x)) (y := (n,x)) a).app (Subtype.val t))
        (Prod.ext rfl (C.left _)))

def induced (f : M.Hom N) :
    Rows.Mor (rows M) (rows N) (Map.app (m := 0) f.base) where
  val {n} z :=
    { val := fun x => f.atVertex (n,x) z
      natural := fun {x y _} a t => Subtype.ext
        (f.val.natural (x := (n,x)) (y := (n,y)) (Arrow.ident n,a) (Subtype.val t)) }
  natural {m n} u _ := Transform.ext fun x _ t => Subtype.ext
    (f.val.natural (x := (m,x)) (y := (n,x)) (u,C.unit x) (Subtype.val t))

theorem weak_iff (f : M.Hom N) : Family.Weak f ↔ HEquiv f.base ∧ (induced f).Weak :=
  ⟨fun h => ⟨h.1,fun z x => h.2 (_,x) z⟩,
    fun h => ⟨h.1,fun ⟨_,x⟩ z => h.2 z x⟩⟩

end Bundle

end
end WeakUnits.Theta.Positive.Rect.Algebra
