module
public import WeakUnits.LargeLocalization

@[expose] public section

/-! # Detecting equivalences from restriction of mapping simplicial sets -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

def name (f : Hom A B) : Hom (terminal 0) (MapSpace A B) where
  app _ := ⟨fun x => f.app x.1,fun b s x => f.nat b s x.1⟩
  nat _ _ _ := rfl

def value (u : Hom (terminal 0) (MapSpace A B)) : Hom A B :=
  let j : Hom A (prod A (vert n (terminal 0))) :=
    ⟨fun x => (x,PUnit.unit),fun _ _ _ => rfl⟩
  j.comp (uncurry (spread u))

def valuePath (u : Hom (cylinder (terminal 0)) (MapSpace A B)) : Hom (cylinder A) B :=
  let j : Hom (cylinder A) (prod A (vert n (cylinder (terminal 0)))) :=
    ⟨fun x => (x.2,x.1,PUnit.unit),fun _ _ _ => rfl⟩
  j.comp (uncurry (spread u))

theorem Homotopic.values {a b : Hom (terminal 0) (MapSpace A B)} (p : Homotopic a b) :
    Homotopic (value a) (value b) := by
  induction p with
  | edge m => exact .edge (valuePath m)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem Homotopic.names {g : Hom A B} (p : Homotopic f g) :
    Homotopic (name f) (name g) :=
  (p.before B).zero.pre (name (Hom.id B))

theorem Invertible.reflect {s t : Hom C A} (e : Invertible f)
    (h : Homotopic (s.comp f) (t.comp f)) : Homotopic s t := by
  obtain ⟨v,l,_⟩ := e
  exact (l.pre s).trans ((h.post v).trans (l.pre t).symm)

theorem restrict_injective {a b : Hom B C} (e : Invertible (restrict f C))
    (h : Homotopic (f.comp a) (f.comp b)) : Homotopic a b :=
  (e.reflect (s := name a) (t := name b) h.names).values

theorem restrict_surjective (e : Invertible (restrict f C)) (a : Hom A C) :
    ∃ b : Hom B C, Homotopic a (f.comp b) := by
  obtain ⟨s,_,h⟩ := e
  exact ⟨value ((name a).comp s),(h.pre (name a)).values⟩

theorem detect (l : Invertible (restrict f A)) (r : Invertible (restrict f B)) :
    Invertible f := by
  obtain ⟨s,h⟩ := restrict_surjective l (Hom.id A)
  exact ⟨s,h,restrict_injective r (h.post f)⟩

end
end WeakUnits.Rezk.Kan
