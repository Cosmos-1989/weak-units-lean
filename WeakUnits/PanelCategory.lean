module
public import WeakUnits.FirstSeam
public import WeakUnits.ReflectiveCone

@[expose] public section

/-! # Reading the punctured presentation category as labelled panels -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Native.Diagram Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
variable {p : Alphabet.Word (FreeSource.two G)}

structure Picture (p : Alphabet.Word (FreeSource.two G)) where
  shape : Profile 2
  large : shape.large
  label : Label G shape
  value : product label = readDisk p

namespace Picture
variable {x y z : Picture p}

def category (p : Alphabet.Word (FreeSource.two G)) : Ordinary.Category.{0,0} where
  Obj := Picture p
  Hom x y := Ref x.label y.label
  one x := Ref.one x.label
  mul := Ref.seq
  left f := Ref.ext ((theta 2).left f.map)
  right f := Ref.ext ((theta 2).right f.map)
  assoc f g h := Ref.ext ((theta 2).assoc f.map g.map h.map)

def actual (x : Picture p) : Presentation p :=
  Diagram.present (N := FreeSource.two G) x.large x.label.val (read_inj x.value)

def read (x : Presentation p) : Picture p := by
  rcases x with ⟨a,h,k,s,e⟩
  cases a with
  | none => exact (h trivial).elim
  | some a => exact ⟨asProfile h,k,⟨PUnit.unit,s⟩,congrArg readDisk e⟩

def toActual (p : Alphabet.Word (FreeSource.two G)) :
    Ordinary.Fun (category p) (presentations p) where
  obj := actual
  map f := ⟨⟨f.map,f.pos⟩,f.act,eq_of_heq (Piece.mk.inj f.eq).2⟩
  one _ := rfl
  mul _ _ := rfl

def asRef {x y : Presentation p} (f : (presentations p).Hom x y) :
    Ref (read x).label (read y).label := by
  rcases x with ⟨a,h,k,s,e⟩
  rcases y with ⟨b,v,l,t,d⟩
  cases a with
  | none => exact (h trivial).elim
  | some a =>
    cases b with
    | none => exact (v trivial).elim
    | some b =>
      exact ⟨f.val.val,f.val.property,f.property.1,
        congrArg (Piece.mk PUnit.unit (A := String.layer (vertical G) (asProfile h).outer))
          f.property.2⟩

def ofActual (p : Alphabet.Word (FreeSource.two G)) :
    Ordinary.Fun (presentations p) (category p) where
  obj := read
  map := asRef
  one := by
    rintro ⟨(_|a),h,k,s,e⟩
    · exact (h trivial).elim
    rfl
  mul := by
    rintro ⟨(_|a),ha,_⟩ ⟨(_|b),hb,_⟩ ⟨(_|c),hc,_⟩ f g
    all_goals first | exact (ha trivial).elim | exact (hb trivial).elim | exact (hc trivial).elim | rfl

theorem retract (a : Bar.Contracts (category p)) : Nonempty (Bar.Contracts (presentations p)) := by
  refine ⟨a.retract (ofActual p) (toActual p) ?_⟩
  have e : Bar.seq (ofActual p) (toActual p) = Bar.ident (presentations p) := by
    apply Bar.fun_ext
    · rintro ⟨(_|a),h,k,s,e⟩
      · exact (h trivial).elim
      rfl
    rintro ⟨(_|a),ha,_⟩ ⟨(_|b),hb,_⟩ f
    all_goals first | exact (ha trivial).elim | exact (hb trivial).elim | rfl
  rw [e]
  exact ⟨fun i => (presentations p).one i,fun f =>
    ((presentations p).right f).trans ((presentations p).left f).symm⟩

end Picture

end Panel

end
end WeakUnits.Cells.Plane
