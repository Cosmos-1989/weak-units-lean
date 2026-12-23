module
public import WeakUnits.NerveComponents
public import WeakUnits.LabelSpace
public import WeakUnits.EntireDiagrams

@[expose] public section

/-! # The category of new sections and the factorization category over a section -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

/-- D consists of the sections that remain discrete in the resolution. -/
structure Fresh (D : Part P) where
  src : C.Obj
  label : P.obj src
  out : ¬ D.has label

def index (D : Part P) : Category.{0,0} where
  Obj := Fresh D
  Hom i j := {f : C.hom i.src j.src // P.res f j.label = i.label}
  one _ := ⟨_,P.ident _⟩
  mul f g := ⟨_,(P.comp f.val g.val _).symm.trans
    ((congrArg (P.res f.val) g.property).trans f.property)⟩
  left f := Subtype.ext (C.left f.val)
  right f := Subtype.ext (C.right f.val)
  assoc f g h := Subtype.ext (C.assoc f.val g.val h.val)

/-- A presentation of s is a shape with a new label and a map extracting s. -/
def presentations (D : Part P) (s : P.obj x) : Diagram.Points (index D) where
  obj i := {f : C.hom x i.src // P.res f i.label = s}
  act f a := ⟨C.mul a.val f.val,(P.comp _ _ _).symm.trans
    ((congrArg (P.res a.val) f.property).trans a.property)⟩
  one a := Subtype.ext (C.right a.val)
  mul f g a := Subtype.ext (C.assoc a.val f.val g.val).symm

abbrev factors (D : Part P) (s : P.obj x) := (presentations D s).elements

def first {s : P.obj x} (h : ¬ D.has s) : (factors D s).Obj :=
  ⟨⟨x,s,h⟩,C.unit x,P.ident _⟩

def root {s : P.obj x} (h : ¬ D.has s) (i : (factors D s).Obj) :
    (factors D s).Hom (first h) i :=
  ⟨⟨i.2.val,i.2.property⟩,Subtype.ext (C.left _)⟩

def initial {s : P.obj x} (h : ¬ D.has s) :
    Bar.Change (Bar.fix (factors D s) (first h)) (Bar.ident _) where
  val := root h
  natural f := Subtype.ext (Subtype.ext ((C.left _).trans (congrArg Subtype.val f.property).symm))

def precompose (D : Part P) (f : C.hom x y) (s : P.obj y) :
    Ordinary.Fun (factors D s) (factors D (P.res f s)) where
  obj i := ⟨i.1,C.mul f i.2.val,(P.comp _ _ _).symm.trans (congrArg (P.res f) i.2.property)⟩
  map g := ⟨g.val,Subtype.ext ((C.assoc _ _ _).trans
    (congrArg (C.mul f) (congrArg Subtype.val g.property)))⟩
  one _ := rfl
  mul _ _ := rfl

theorem old_before {s : P.obj y} (f : C.hom x y) (h : ¬ D.has (P.res f s)) :
    ¬ D.has s := fun e => h (D.stable f e)

end WeakUnits.Theta.Attachment
