module
public import WeakUnits.RelativeNerveFamilies

@[expose] public section

/-! # Mapping simplicial sets represent families and their vertical homotopies -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {S : Space.{u} 0} {X : Space.{v} n} {Y : Space.{w} n} {A : Space.{z} n}

def enclose (f : Hom (prod X (vert n S)) Y) : Hom S (MapSpace X Y) :=
  narrow (curry f)

def unpack (g : Hom S (MapSpace X Y)) : Hom (prod X (vert n S)) Y :=
  uncurry (spread g)

theorem unpack_enclose (f : Hom (prod X (vert n S)) Y) : unpack (enclose f) = f := by
  unfold unpack enclose
  rw [spread_narrow,applied]

theorem enclose_unpack (g : Hom S (MapSpace X Y)) : enclose (unpack g) = g := by
  unfold unpack enclose
  rw [abstracted]
  exact narrow_spread g

theorem enclose_comp (f : Hom (prod X (vert n S)) Y) (j : Hom A X) :
    enclose ((prodMap j (Hom.id (vert n S))).comp f) = (enclose f).comp (restrict j Y) := rfl

theorem unpack_comp (g : Hom S (MapSpace X Y)) (j : Hom A X) :
    unpack (g.comp (restrict j Y)) = (prodMap j (Hom.id (vert n S))).comp (unpack g) := rfl

theorem Homotopic.enclosed {f g : Hom (prod X (vert n S)) Y} (d : Homotopic f g) :
    Homotopic (enclose f) (enclose g) := by
  induction d with
  | edge h => exact .edge (enclose (S := cylinder S) ((unswap X (vert n S)).comp h))
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem Homotopic.unpacked {a b : Hom S (MapSpace X Y)} (d : Homotopic a b) :
    Homotopic (unpack a) (unpack b) := by
  induction d with
  | edge h => exact .edge ((swap X (vert n S)).comp (unpack h))
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem of_test {X Y : Space.{1} n} {i : Hom X Y}
    (surj : ∀ {T : Space.{1} n} (a : Hom T Y), ∃ g : Hom T X, Homotopic (g.comp i) a)
    (inj : ∀ {T : Space.{1} n} (a b : Hom T X),
      Homotopic (a.comp i) (b.comp i) → Homotopic a b) : Invertible i := by
  obtain ⟨s,h⟩ := surj (Hom.id Y)
  exact ⟨s,inj _ _ (h.symm.pre i),h.symm⟩

end
end WeakUnits.Rezk.Kan
