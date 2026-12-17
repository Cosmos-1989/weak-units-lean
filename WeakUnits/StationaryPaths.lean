module
public import WeakUnits.StationaryLift
public import WeakUnits.OverEquivalence

@[expose] public section

/-! # Zigzags of homotopies stationary on a specified subspace -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Path
variable {f g : Hom P Q} (H : Path f g)

def slab : Map (Track.slab P.space) Q.space where
  app x := H.run x.1 x.2
  natural u x := H.natural u x.1 x.2

def Still (U : Sub P.space) := ∀ {n} (x : P.space.obj n), U.has x → ∀ t, H.run x t = f.map.app x

end Path

inductive Rel (U : Sub P.space) : Hom P Q → Hom P Q → Prop where
  | step {f g : Hom P Q} (H : Path f g) : H.Still U → Rel U f g
  | symm {f g : Hom P Q} : Rel U f g → Rel U g f
  | trans {f g h : Hom P Q} : Rel U f g → Rel U g h → Rel U f h

namespace Rel
variable {U : Sub P.space} {f g h : Hom P Q}

theorem refl (U : Sub P.space) (f : Hom P Q) : Rel U f f :=
  .step ⟨⟨fun x _ => f.map.app x,fun u x _ => f.map.natural u x,fun _ => rfl,fun _ => rfl⟩,
    fun x _ => f.base x⟩ (fun _ _ _ => rfl)

theorem of_eq (e : f = g) : Rel U f g := e ▸ refl U f

theorem pre (s : Rel U f g) (p : Hom T P) {V : Sub T.space}
    (k : ∀ {n} (x : T.space.obj n), V.has x → U.has (p.map.app x)) :
    Rel V (p.seq f) (p.seq g) := by
  induction s with
  | step H v => exact .step (H.pre p) (fun x w t => v _ (k x w) t)
  | symm _ e => exact .symm e
  | trans _ _ e h => exact .trans e h

theorem forget (s : Rel U f g) : Zigzag f g := by
  induction s with
  | step H _ => exact .step H
  | symm _ e => exact .symm e
  | trans _ _ e h => exact .trans e h

variable (U) (p : Hom T Q)

def Crosses (f g : Hom P Q) := ∀ r : Hom P T, r.seq p = f →
  ∃ s : Hom P T, s.seq p = g ∧ (∀ {n} (x : P.space.obj n), U.has x → s.map.app x = r.map.app x) ∧
    Zigzag r s

theorem chain (a : Crosses U p f g) (b : Crosses U p g h) : Crosses U p f h := by
  intro r e
  obtain ⟨s,i,v,m⟩ := a r e
  obtain ⟨t,j,w,l⟩ := b s i
  exact ⟨t,j,fun x k => (w x k).trans (v x k),m.trans l⟩

end Rel

end Over
end WeakUnits.Pasting
