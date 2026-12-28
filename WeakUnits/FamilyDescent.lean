module
public import WeakUnits.ContractibleSubfamily

@[expose] public section

/-! # A small-support criterion for an equivalence of large fibrant spaces -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {D : Space.{w} n} {f : Hom A B}

namespace Descent
variable {X Y Z T : Space.{1} n} {f : Hom X Y} {i : Hom T Y} {g : Hom Z Y}

/-- Any small family in the target lies inside one subobject through
which the given map factors as an equivalence. -/
def Covered (f : Hom X Y) : Prop :=
  ∀ d : Family Y, ∃ (T : Space.{1} n) (i : Hom T Y) (v : Hom X T),
    Mono i ∧ Invertible v ∧ v.comp i = f ∧ d.In (range i)

def cells {A : Space.{0} n} (a : Hom A Y) : Family Y where
  I := Σ p, Σ k, A.pt p k
  shape x := x.1
  degree x := x.2.1
  val x := a.app x.2.2

variable {R S : Space.{0} n}

theorem Covered.two (h : Covered f) (a : Hom R Y) (b : Hom S Y) :
    ∃ (T : Space.{1} n) (i : Hom T Y) (v : Hom X T) (x : Hom R T) (y : Hom S T),
      Mono i ∧ Invertible v ∧ v.comp i = f ∧ x.comp i = a ∧ y.comp i = b := by
  let w : Bool → Family Y := fun p => if p then cells a else cells b
  obtain ⟨T,i,v,d,u,r,l⟩ := h (Family.join w)
  have m : (cells a).In (range i) := Family.part l true
  have t : (cells b).In (range i) := Family.part l false
  obtain ⟨x,e⟩ := d.factor_through a (fun z => m ⟨_,_,z⟩)
  obtain ⟨y,c⟩ := d.factor_through b (fun z => t ⟨_,_,z⟩)
  exact ⟨T,i,v,x,y,d,u,r,e,c⟩

theorem Covered.trivial (h : Covered f) (d : FibreMap g) (k : Fibrant Z)
    (j : Hom X Z) (l : j.comp g = f) (u : Invertible j) : Trivial g := by
  obtain ⟨p,_,t⟩ := u
  intro s _ a b e
  obtain ⟨w,w₀,w₁⟩ := (t.pre a).single k
  obtain ⟨T,i,v,c,y,m,r,q,z,o⟩ := h.two b (w.comp g)
  subst b
  exact solve d m j v (l.trans q.symm) r a c e (a.comp p) w w₀ w₁ y o.symm

theorem Covered.invertible (h : Covered f) (a : Fibrant X) (b : Fibrant Y) : Invertible f := by
  have d : FibreMap (Tree.down Cylinder f) := Tree.right _ _ _
  have k := d.domain b
  have w := Anodyne.invertible (anodyne_up f) a k
  have j : Trivial (Tree.down Cylinder f) := h.trivial d k _ rfl w
  exact w.comp (Trivial.invertible j)

end Descent
end
end WeakUnits.Rezk.Kan
