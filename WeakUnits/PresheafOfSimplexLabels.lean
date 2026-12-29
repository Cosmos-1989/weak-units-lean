module
public import WeakUnits.IndexedLocalization
public import WeakUnits.BarMaps

@[expose] public section

/-! # The category of simplices of a simplicial presheaf, including changes of the presheaf index -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

structure Cell (X : Pre C) where
  site : C.Obj
  dim : Nat
  val : (X.obj site).obj dim

def pull (X : Pre C) (a : C.hom i j) (u : Arrow m n) (x : (X.obj j).obj n) :=
  (X.act a).app ((X.obj j).act u x)

theorem pull_unit (x : (X.obj i).obj n) :
    pull X (C.unit i) (Arrow.ident n) x = x :=
  (X.ident _).trans ((X.obj i).ident x)

theorem pull_mul {l} (a : C.hom i j) (b : C.hom j k) (u : Arrow l m) (v : Arrow m n)
    (x : (X.obj k).obj n) :
    pull X a u (pull X b v x) = pull X (C.mul a b) (u.comp v) x :=
  (congrArg (X.act a).app ((X.act b).natural u ((X.obj k).act v x)).symm).trans
    ((X.comp a b _).trans (congrArg (X.act (C.mul a b)).app ((X.obj k).comp u v x)))

structure Edge (x y : Cell X) where
  site : C.hom x.site y.site
  op : Arrow x.dim y.dim
  over : pull X site op y.val = x.val

theorem Edge.ext {x y : Cell X} {f g : Edge x y}
    (a : f.site = g.site) (b : f.op = g.op) : f = g := by
  cases f
  cases g
  cases a
  cases b
  rfl

def category (X : Pre C) : Ordinary.Category.{0,0} where
  Obj := Cell X
  Hom := Edge
  one x := ⟨C.unit _,Arrow.ident _,pull_unit x.val⟩
  mul f g := ⟨C.mul f.site g.site,f.op.comp g.op,(pull_mul _ _ _ _ _).symm.trans
    ((congrArg (pull X f.site f.op) g.over).trans f.over)⟩
  left _ := Edge.ext (C.left _) rfl
  right _ := Edge.ext (C.right _) rfl
  assoc _ _ _ := Edge.ext (C.assoc _ _ _) rfl

def change (d : Transform X Y) : Ordinary.Fun (category X) (category Y) where
  obj x := ⟨x.site,x.dim,(d.val _).app x.val⟩
  map f := ⟨f.site,f.op,by
    unfold pull
    exact (congrArg (Y.act _).app ((d.val _).natural f.op _).symm).trans
      ((d.natural f.site _).symm.trans (congrArg (d.val _).app f.over))⟩
  one _ := rfl
  mul _ _ := rfl

abbrev Values (X : Pre C) := Bar.Diagram (category X)

structure Good (A : Values X) : Prop where
  kan : ∀ x, KanObject (A.obj x)
  localize : ∀ {i m n} (x : (X.obj i).obj n) (u : Arrow m n),
    HEquiv (A.res (a := ⟨i,m,(X.obj i).act u x⟩) (b := ⟨i,n,x⟩)
      ⟨C.unit i,u,X.ident _⟩)

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
