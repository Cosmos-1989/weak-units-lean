module
public import WeakUnits.SmallClosedModels
public import WeakUnits.FamilyAdjunction

@[expose] public section

/-! # Simultaneous small factorization of two parametrized families -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}
variable {A D : Space.{0} 1} {S T : Space.{0} 0} {Z : Space.{u} 1}

def sum (A D : Space.{0} 1) : Space.{0} 1 where
  pt p k := A.pt p k ⊕ D.pt p k
  res b s := Sum.map (A.res b s) (D.res b s)
  ident := by
    rintro _ _ (x|y)
    · exact congrArg Sum.inl (A.ident x)
    exact congrArg Sum.inr (D.ident y)
  comp := by
    rintro _ _ _ _ _ _ a b s t (x|y)
    · exact congrArg Sum.inl (A.comp a b s t x)
    exact congrArg Sum.inr (D.comp a b s t y)

def left (A D : Space.{0} 1) : Hom A (sum A D) := ⟨Sum.inl,fun _ _ _ => rfl⟩
def right (A D : Space.{0} 1) : Hom D (sum A D) := ⟨Sum.inr,fun _ _ _ => rfl⟩

def both (a : Hom A Z) (b : Hom D Z) : Hom (sum A D) Z where
  app := Sum.elim a.app b.app
  nat := by
    rintro _ _ _ _ i s (x|y)
    · exact a.nat i s x
    exact b.nat i s y

abbrev push (A : Space.{0} 1) {V : Space.{0} 1} (d : Hom V Z) :=
  zeroMap (post A d)

theorem push_mono {V : Space.{0} 1} {d : Hom V Z} (m : Mono d) (A : Space.{0} 1) :
    Mono (push A d) := fun _ _ _ _ e => cancel m e

theorem Complete.pair (c : Complete Z) (a : Hom S (MapSpace A Z)) (b : Hom T (MapSpace D Z)) :
    ∃ (V : Space.{0} 1) (d : Hom V Z) (a' : Hom S (MapSpace A V)) (b' : Hom T (MapSpace D V)),
      Mono d ∧ Complete V ∧ a'.comp (push A d) = a ∧ b'.comp (push D d) = b := by
  obtain ⟨V,d,v,m,e,k⟩ := c.factor (both (unpack a) (unpack b))
  refine ⟨V,d,enclose ((left _ _).comp v),enclose ((right _ _).comp v),m,k,?_,?_⟩
  · exact (congrArg (fun t => enclose ((left _ _).comp t)) e).trans (enclose_unpack a)
  exact (congrArg (fun t => enclose ((right _ _).comp t)) e).trans (enclose_unpack b)

end
end WeakUnits.Rezk.Kan.Basis
