module
public import WeakUnits.RestrictedFibration

@[expose] public section

/-! # Filling squares whose boundary maps deform into a family of centres -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {D : Space.{w} n} {f : Hom A B}

namespace Descent
variable {X Y Z T : Space.{1} n} {f : Hom X Y} {i : Hom T Y} {g : Hom Z Y}

/-- A map into the total space supplies centres as soon as its composite
with the projection is invertible. The deformation of the boundary need
only be given on the particular small domain of the lifting problem. -/
theorem by_centres (h : FibreMap g) (j : Hom X Z) (u : Invertible (j.comp g))
    {S : Part B} (a : Hom S.obj Z) (b : Hom B Y) (e : a.comp g = (incl S).comp b)
    (v : Hom S.obj X) (t : Homotopic a (v.comp j)) :
    ∃ l : Hom B Z, (incl S).comp l = a ∧ l.comp g = b := by
  obtain ⟨p,r,s⟩ := u
  obtain ⟨q,c,w⟩ := h.section_of (g := p.comp j) s.symm
  have l : Homotopic j ((j.comp g).comp q) := (r.post j).trans (w.pre (j.comp g))
  exact lift_of_centred h c a b e
    ((centred_iff c h t).mpr (centred c h (v.comp j) (l.pre v)))

theorem solve (h : FibreMap g) (d : Mono i) (j : Hom X Z) (v : Hom X T)
    (r : j.comp g = v.comp i) (u : Invertible v)
    {S : Part B} (a : Hom S.obj Z) (b : Hom B T)
    (e : a.comp g = (incl S).comp (b.comp i)) (x : Hom S.obj X)
    (w : Hom (cylinder S.obj) Z) (l : evaluate w 0 = a) (t : evaluate w 1 = x.comp j)
    (y : Hom (cylinder S.obj) T) (q : w.comp g = y.comp i) :
    ∃ c : Hom B Z, (incl S).comp c = a ∧ c.comp g = b.comp i := by
  let a' : Hom S.obj (obj g i) := pair a ((incl S).comp b) e
  let j' : Hom X (obj g i) := pair j v r
  have m : Homotopic a' (x.comp j') :=
    .of_edge (pair w y q) (cancel d l) (cancel d t)
  obtain ⟨z,k,f⟩ := by_centres (fibration h i) j' u a' b rfl x m
  exact ⟨z.comp (total g i),congrArg (fun b => Hom.comp b (total g i)) k,
    Hom.ext fun p => (z.app p).property.trans (congrArg i.app (app_eq f p))⟩

end Descent
end
end WeakUnits.Rezk.Kan
