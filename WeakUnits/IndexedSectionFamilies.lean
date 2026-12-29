module
public import WeakUnits.RelativeFamiliesOverBases

@[expose] public section

/-! # Simplicial families with an additional presheaf index and a varying base -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}

def shape (C : Cat) : Ordinary.Category.{0,0} where
  Obj := C.Obj
  Hom := C.hom
  one := C.unit
  mul := C.mul
  left := C.left
  right := C.right
  assoc := C.assoc

abbrev Condition := ∀ {X : Pre delta} {S : Simp}, Transform X (base S) → Prop
def Ready : Condition := fun q => Injective q ∧ Cartesian q
def LocallyConstant : Condition := fun {X _} q => Columns X ∧ Local q

/-- The projection records the labelling simplex of each piece. The
extra presheaf variable can include both strings and inner cell shapes. -/
structure IndexedFamily (B : Bases J C) (P : Condition) where
  parameter : J.Obj
  rows : Indexed.Target (shape C) delta
  proj : ∀ i, Transform (rows.obj i) (base ((B.obj parameter).obj i))
  over : ∀ {i j} (a : C.hom i j),
    (rows.res a).thenMap (proj i) = (proj j).thenMap (baseMap ((B.obj parameter).act a))
  good : ∀ i, P (proj i)

namespace IndexedFamily
variable {P : Condition} {M N R : IndexedFamily B P}

structure Hom (M N : IndexedFamily B P) where
  base : J.Hom M.parameter N.parameter
  val : ∀ i, Transform (M.rows.obj i) (N.rows.obj i)
  natural : ∀ {i j} (u : C.hom i j),
    (M.rows.res u).thenMap (val i) = (val j).thenMap (N.rows.res u)
  over : ∀ i, (val i).thenMap (N.proj i) =
    (M.proj i).thenMap (baseMap ((B.map base).val i))

theorem Hom.ext {f g : Hom M N} (e : f.base = g.base) (h : ∀ i, f.val i = g.val i) :
    f = g := by
  cases f
  cases g
  cases e
  cases funext h
  rfl

def ident (M : IndexedFamily B P) : M.Hom M where
  base := J.one M.parameter
  val _ := Transform.id _
  natural _ := rfl
  over _ := by rw [B.one]; rfl

def compose (f : M.Hom N) (g : N.Hom R) : M.Hom R where
  base := J.mul f.base g.base
  val i := (f.val i).thenMap (g.val i)
  natural {i j} u :=
    (congrArg (fun p => Transform.thenMap p (g.val i)) (f.natural u)).trans
      (congrArg (f.val j).thenMap (g.natural u))
  over i := by
    rw [B.mul]
    exact (congrArg (f.val i).thenMap (g.over i)).trans
      (congrArg (fun p => Transform.thenMap p (baseMap ((B.map g.base).val i))) (f.over i))

def Hom.on (f : M.Hom N) (i : C.Obj) (x : ((B.obj M.parameter).obj i).obj n) :=
  onSimplex _ _ (f.over i) x

def Weak (f : M.Hom N) : Prop :=
  J.weak f.base ∧ ∀ i n (x : ((B.obj M.parameter).obj i).obj n), HEquiv (f.on i x)

end IndexedFamily

end
end WeakUnits.Theta.Bisimplex.Total.Families
