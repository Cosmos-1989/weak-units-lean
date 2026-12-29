module
public import WeakUnits.SimplexSystemLocalization
public import WeakUnits.IndexedTarget

@[expose] public section

/-! # Families over a presheaf of spaces with functorial change of the indexing presheaf -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}

/-- The parameter may in particular be an object space, with base at
outer degree m equal to its (m+1)-fold power. -/
structure Bases (J : Relative.{1,0}) (C : Cat) where
  obj : J.Obj → Pre C
  map : ∀ {x y}, J.Hom x y → Transform (obj x) (obj y)
  one : ∀ x, map (J.one x) = Transform.id (obj x)
  mul : ∀ {x y z} (a : J.Hom x y) (b : J.Hom y z),
    map (J.mul a b) = (map a).thenMap (map b)

variable {B : Bases J C}

structure Family (B : Bases J C) where
  parameter : J.Obj
  space : Pre C
  proj : Transform space (B.obj parameter)
  kan : ∀ i, KanFibration (proj.val i)

namespace Family
variable {M N R : Family B}

structure Hom (M N : Family B) where
  base : J.Hom M.parameter N.parameter
  val : Transform M.space N.space
  over : val.thenMap N.proj = M.proj.thenMap (B.map base)

theorem Hom.ext {f g : Hom M N} (e : f.base = g.base) (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases e
  cases h
  rfl

def ident (M : Family B) : Hom M M where
  base := J.one M.parameter
  val := Transform.id _
  over := by rw [B.one]; rfl

def compose (f : Hom M N) (g : Hom N R) : Hom M R where
  base := J.mul f.base g.base
  val := f.val.thenMap g.val
  over := by
    rw [B.mul]
    exact (congrArg f.val.thenMap g.over).trans
      (congrArg (fun p => Transform.thenMap p (B.map g.base)) f.over)

theorem Hom.square (f : M.Hom N) (i : C.Obj) :
    (f.val.val i).thenMap (N.proj.val i) =
      (M.proj.val i).thenMap ((B.map f.base).val i) :=
  congrArg (fun p => Transform.val p i) f.over

def Hom.atVertex (f : M.Hom N) (i : C.Obj) (x : ((B.obj M.parameter).obj i).obj 0) :=
  onFibre _ _ (f.square i) x

def Weak (f : M.Hom N) : Prop :=
  J.weak f.base ∧ ∀ i x, HEquiv (f.atVertex i x)

end Family

end
end WeakUnits.Theta.Bisimplex.Total.Families
