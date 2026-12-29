module
public import Geometry.FullDiagrams
public import Geometry.SmallFactorizations
public import WeakUnits.MonomorphismTests

@[expose] public section

/-! # Transport of squares and a generating family for all monomorphisms -/
namespace WeakUnits.Geometry.Sites.Recognition
open CategoryTheory Limits Opposite MorphismProperty
open Theta
noncomputable section
variable {I : Theta.Cat} {A B X Y : Full I}

theorem lift_iff (u : A ⟶ B) (f : X ⟶ Y) :
    HasLiftingProperty u f ↔ SmallObject.Lifts (readMap u) (readMap f) := by
  constructor
  · intro h a b e
    obtain ⟨s,rfl⟩ := (maps A X).symm.surjective a
    obtain ⟨t,rfl⟩ := (maps B Y).symm.surjective b
    have q : CategoryTheory.CommSq s u f t := ⟨read_injective e⟩
    exact ⟨readMap q.lift,congrArg readMap q.fac_left,congrArg readMap q.fac_right⟩
  intro h
  constructor
  intro s t e
  obtain ⟨v,l,r⟩ := h (readMap s) (readMap t) (congrArg readMap e.w)
  obtain ⟨z,rfl⟩ := (maps B X).symm.surjective v
  exact ⟨⟨z,read_injective l,read_injective r⟩⟩

abbrev Panel (I : Theta.Cat) := Bounded.Monos.Panel I

def seed (u : Panel I) : simplicial u.part.obj ⟶ simplicial u.shape.obj :=
  transform u.part.incl

theorem seed_mono (u : Panel I) : Mono (seed u) := (mono_iff _).mpr u.part.mono

def generating (I : Theta.Cat) : MorphismProperty (Full I) :=
  ofHoms (fun u : Panel I => seed u)

theorem below (I : Theta.Cat) : generating I ≤ monomorphisms (Full I) := by
  rintro _ _ _ ⟨u⟩
  exact seed_mono u

theorem right (I : Theta.Cat) : (generating I).rlp = (monomorphisms (Full I)).rlp := by
  apply le_antisymm _ (antitone_rlp (below I))
  intro X Y f h A B i k
  apply (lift_iff i f).mpr
  exact Bounded.Monos.enough (fun u => (lift_iff (seed u) f).mp (h _ ⟨u⟩))
    _ ((mono_iff _).mp k)

end
end WeakUnits.Geometry.Sites.Recognition
