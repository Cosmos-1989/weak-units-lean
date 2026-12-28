module
public import WeakUnits.FullTupleRange
public import WeakUnits.SingleHomotopy

@[expose] public section

/-! # Restricting the lifting problem to a subspace of the base -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {D : Space.{w} n} {f : Hom A B}

namespace Descent
variable {X Y Z T : Space.{1} n} {f : Hom X Y} {i : Hom T Y} {g : Hom Z Y}

/-- Pullback of a map along a member of a covering family. -/
def obj (g : Hom Z Y) (i : Hom T Y) : Space.{1} n where
  pt p k := {x : Z.pt p k × T.pt p k // g.app x.1 = i.app x.2}
  res b s x := ⟨(Z.res b s x.val.1,T.res b s x.val.2),
    (g.nat b s _).trans ((congrArg (Y.res b s) x.property).trans (i.nat b s _).symm)⟩
  ident _ := Subtype.ext (Prod.ext (Z.ident _) (T.ident _))
  comp b c s t _ := Subtype.ext (Prod.ext (Z.comp b c s t _) (T.comp b c s t _))

def total (g : Hom Z Y) (i : Hom T Y) : Hom (obj g i) Z := ⟨fun x => x.val.1,fun _ _ _ => rfl⟩
def base (g : Hom Z Y) (i : Hom T Y) : Hom (obj g i) T := ⟨fun x => x.val.2,fun _ _ _ => rfl⟩

def pair (a : Hom A Z) (b : Hom A T) (e : a.comp g = b.comp i) : Hom A (obj g i) :=
  ⟨fun x => ⟨(_, _),app_eq e x⟩,fun r s x => Subtype.ext (Prod.ext (a.nat r s x) (b.nat r s x))⟩

theorem square (g : Hom Z Y) (i : Hom T Y) : (total g i).comp g = (base g i).comp i :=
  Hom.ext fun x => x.property

theorem cancel (h : Mono i) {a b : Hom A (obj g i)} (e : a.comp (total g i) = b.comp (total g i)) :
    a = b := by
  apply Hom.ext
  intro p k x
  have q : (a.app x).val.1 = (b.app x).val.1 := app_eq e x
  exact Subtype.ext (Prod.ext q (h _ _ ((a.app x).property.symm.trans
    ((congrArg g.app q).trans (b.app x).property))))

theorem fibration (h : FibreMap g) (i : Hom T Y) : FibreMap (base g i) := by
  intro t k a b e
  obtain ⟨c,l,r⟩ := h t k (a.comp (total g i)) (b.comp i) (Hom.ext fun x =>
    (a.app x).property.trans (congrArg i.app (app_eq e x)))
  exact ⟨pair c b r,Hom.ext fun x => Subtype.ext (Prod.ext (app_eq l x) (app_eq e x).symm),rfl⟩

end Descent
end
end WeakUnits.Rezk.Kan
