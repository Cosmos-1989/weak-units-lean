module
public import WeakUnits.RelativeDiagrams

@[expose] public section

/-! # Marking the two axes of a product of indexing categories -/

namespace WeakUnits.Ordinary.Diagrams
noncomputable section
variable {I J K : Relative.{0,0}} {C D E : Relative.{1,0}}

def square (J I : Relative.{0,0}) : Category.{0,0} where
  Obj := J.Obj × I.Obj
  Hom x y := J.Hom x.1 y.1 × I.Hom x.2 y.2
  one x := (J.one x.1,I.one x.2)
  mul f g := (J.mul f.1 g.1,I.mul f.2 g.2)
  left _ := Prod.ext (J.left _) (I.left _)
  right _ := Prod.ext (J.right _) (I.right _)
  assoc _ _ _ := Prod.ext (J.assoc _ _ _) (I.assoc _ _ _)

/-- Axis markings encode two independent preservation conditions even
when neither input marks its identities. -/
inductive Axis (J I : Relative.{0,0}) :
    {a b : (square J I).Obj} → (square J I).Hom a b → Prop
  | outer {x y : J.Obj} (f : J.Hom x y) (h : J.weak f) (i : I.Obj) :
      Axis J I (a := (x,i)) (b := (y,i)) (f,I.one i)
  | inner (x : J.Obj) {i k : I.Obj} (g : I.Hom i k) (h : I.weak g) :
      Axis J I (a := (x,i)) (b := (x,k)) (J.one x,g)

def product (J I : Relative.{0,0}) : Relative.{0,0} := ⟨square J I,Axis J I⟩

def row (I : Relative.{0,0}) (x : J.Obj) : RelFun I (product J I) where
  obj i := (x,i)
  map g := (J.one x,g)
  one _ := rfl
  mul _ _ := Prod.ext (J.left _).symm rfl
  weak _ h := .inner _ _ h

def column (J : Relative.{0,0}) (i : I.Obj) : RelFun J (product J I) where
  obj x := (x,i)
  map f := (f,I.one i)
  one _ := rfl
  mul _ _ := Prod.ext rfl (I.left _).symm
  weak _ h := .outer _ h _

theorem factor {x y : J.Obj} {i k : I.Obj} (f : J.Hom x y) (g : I.Hom i k) :
    (product J I).mul ((column (I := I) J i).map f) ((row (J := J) I y).map g) =
      ((f,g) : (product J I).Hom (x,i) (y,k)) :=
  Prod.ext (J.right _) (I.left _)

theorem exchange {x y : J.Obj} {i k : I.Obj} (f : J.Hom x y) (g : I.Hom i k) :
    (product J I).mul ((row (J := J) I x).map g) ((column (I := I) J k).map f) =
    (product J I).mul ((column (I := I) J i).map f) ((row (J := J) I y).map g) :=
  (Prod.ext (J.left _) (I.right _)).trans (factor (J := J) (I := I) f g).symm

end
end WeakUnits.Ordinary.Diagrams
