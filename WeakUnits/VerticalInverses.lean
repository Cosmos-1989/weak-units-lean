module
public import WeakUnits.VerticalResolution

@[expose] public section

/-! # Cancellation and precomposition for vertical homotopy equivalences -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

def Invertible (f : Hom A B) :=
  ∃ s : Hom B A, Homotopic (Hom.id A) (f.comp s) ∧ Homotopic (Hom.id B) (s.comp f)

theorem Invertible.id (A : Space.{u} n) : Invertible (Hom.id A) :=
  ⟨Hom.id _,.refl _,.refl _⟩

theorem Invertible.replace {h : Hom A B} (a : Invertible f) (b : Homotopic f h) : Invertible h := by
  obtain ⟨s,l,r⟩ := a
  exact ⟨s,l.trans (b.post s),r.trans (b.pre s)⟩

theorem Invertible.comp (a : Invertible f) (b : Invertible g) : Invertible (f.comp g) := by
  obtain ⟨s,l,r⟩ := a
  obtain ⟨t,j,k⟩ := b
  exact ⟨t.comp s,l.trans ((j.pre f).post s),k.trans ((r.pre t).post g)⟩

theorem Invertible.cancel_left (a : Invertible f) (b : Invertible (f.comp g)) :
    Invertible g := by
  obtain ⟨s,l,r⟩ := a
  have d : Invertible s := ⟨f,r,l⟩
  exact (d.comp b).replace (r.post g).symm

theorem Invertible.cancel_right (a : Invertible g) (b : Invertible (f.comp g)) :
    Invertible f := by
  obtain ⟨t,j,k⟩ := a
  have d : Invertible t := ⟨g,k,j⟩
  exact (b.comp d).replace (j.pre f).symm

theorem Trivial.invertible {A B : Space.{u} n} {f : Hom A B} (t : Trivial f) :
    Invertible f := by
  obtain ⟨s,e⟩ := section_of_lifts t.lifts
  obtain ⟨w,k,_⟩ := homotopy t.lifts (Hom.id A) (f.comp s) (fun x => (e (f.app x)).symm)
  have j : s.comp f = Hom.id B := Hom.ext e
  exact ⟨s,.of_edge w (Hom.ext (k 0)) (Hom.ext (k 1)),j.symm ▸ Homotopic.refl _⟩

def sweep (h : Hom (cylinder A) B) (p : Shape n) (t : Delta k 1) :
    Hom (prod A (simplex p k)) (prod B (simplex p k)) where
  app x := (h.app (x.2.2.comp t,x.1),x.2)
  nat a s x := Prod.ext (h.nat a s (x.2.2.comp t,x.1)) rfl

def sweepPower (h : Hom (cylinder A) B) (C : Space.{w} n) :
    Hom (cylinder (power B C)) (power A C) where
  app x := (sweep h _ x.1).comp x.2
  nat _ _ _ := rfl

theorem Homotopic.before {h : Hom A B} (e : Homotopic f h) (C : Space.{w} n) :
    Homotopic (Kan.pre f C) (Kan.pre h C) := by
  induction e with
  | edge m => exact .edge (sweepPower m C)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem Invertible.before (d : Invertible f) (C : Space.{w} n) :
    Invertible (pre f C) := by
  obtain ⟨s,l,r⟩ := d
  exact ⟨pre s C,r.before C,l.before C⟩

end
end WeakUnits.Rezk.Kan
