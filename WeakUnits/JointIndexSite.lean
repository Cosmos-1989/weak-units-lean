module
public import WeakUnits.IndexedTarget
public import WeakUnits.RowFunctorial
public import WeakUnits.RepresentableRows

@[expose] public section

/-! # The product indexing site for an arbitrary small diagram -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive
namespace JointSite

/-- Add one formal terminal object to the product. This site also works
    for indexing categories without terminal objects. -/
def Hom (J : Category.{0,0}) (C : Cat) :
    Option (J.Obj × C.Obj) → Option (J.Obj × C.Obj) → Type
  | _, none => Unit
  | none, some _ => Empty
  | some x, some y => J.Hom x.1 y.1 × C.hom x.2 y.2

def unit (J : Category.{0,0}) (C : Cat) : ∀ x, Hom J C x x
  | none => ()
  | some x => (J.one x.1,C.unit x.2)

def mul (J : Category.{0,0}) (C : Cat) : ∀ {x y z},
    Hom J C x y → Hom J C y z → Hom J C x z
  | _, _, none, _, _ => ()
  | _, none, some _, _, f => nomatch f
  | none, some _, some _, f, _ => nomatch f
  | some _, some _, some _, f, g => (J.mul f.1 g.1,C.mul f.2 g.2)

def site (J : Category.{0,0}) (C : Cat) : Cat where
  Obj := Option (J.Obj × C.Obj)
  hom := Hom J C
  unit := unit J C
  mul := mul J C
  left := by
    rintro (_|a) (_|b) f
    · rfl
    · cases f
    · rfl
    exact Prod.ext (J.left f.1) (C.left f.2)
  right := by
    rintro (_|a) (_|b) f
    · rfl
    · cases f
    · rfl
    exact Prod.ext (J.right f.1) (C.right f.2)
  assoc := by
    intro a b c d f g h
    cases d with
    | none => rfl
    | some d =>
      cases c with
      | none => cases h
      | some c =>
        cases b with
        | none => cases g
        | some b =>
          cases a with
          | none => cases f
          | some a => exact Prod.ext (J.assoc f.1 g.1 h.1) (C.assoc f.2 g.2 h.2)
  pt := none
  last _ := ()
  unique _ := rfl

abbrev atPair (a : J.Obj) (x : C.Obj) : (site J C).Obj := some (a,x)
abbrev pair (i : J.Hom a b) (f : C.hom x y) :
    (site J C).hom (atPair a x) (atPair b y) := (i,f)

theorem act_comp (Z : Pre (site J C)) (f : J.Hom a b) (g : J.Hom b c)
    (u : C.hom x y) (v : C.hom y z) (t : (Z.obj (atPair c z)).obj n) :
    (Z.act (pair f u)).app ((Z.act (pair g v)).app t) =
      (Z.act (pair (J.mul f g) (C.mul u v))).app t := Z.comp _ _ t

end JointSite

end
end WeakUnits.Theta.Indexed
