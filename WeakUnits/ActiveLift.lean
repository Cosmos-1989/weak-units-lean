module
public import WeakUnits.VertexOccurrences

@[expose] public section

/-! # Unique lifting of a labelled active operator from its globular pieces -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {p : NatMap K L} {f : C.hom x y} {r : K.obj x} {s : L.obj y}


def Fits (p : NatMap K L) (f : C.hom x y) (r : K.obj x) (s : L.obj y) (a : K.obj y) :=
  K.res f a = r ∧ p.app a = s

def Lifts (p : NatMap K L) (f : C.hom x y) (r : K.obj x) (s : L.obj y) :=
  ∃ a, Fits p f r s a ∧ ∀ b, Fits p f r s b → b = a

def Cartesian (S : Support C) (p : NatMap K L) (r : K.obj x) :=
  ∀ {y} (f : C.hom x y), S.active f → ∀ s, L.res f s = p.app r → Lifts p f r s

theorem Lifts.eq {a b} (h : Lifts p f r s) (a₁ : Fits p f r s a)
    (b₁ : Fits p f r s b) : a = b := by
  obtain ⟨u,_,e⟩ := h
  exact (e _ a₁).trans (e _ b₁).symm

structure Pieces (S : Support C) (p : NatMap K L) (f : C.hom x y) (r : K.obj x) (s : L.obj y) :
    Prop where
  atGlobe : ∀ {g} (i : C.hom g x), S.globe g → S.inert i →
    Lifts p (S.principal (C.mul i f)) (K.res i r) (L.res (S.embed (C.mul i f)) s)

theorem pieces (e : L.res f s = p.app r)
    (a : ∀ {g} (i : C.hom g x), S.globe g → S.inert i → Cartesian S p (K.res i r)) :
    Pieces S p f r s := by
  constructor
  intro g i h k
  apply a i h k _ (S.spec _).1
  rw [L.comp,(S.spec _).2.2,← L.comp,e,p.natural]

namespace Pieces
variable (d : Pieces S p f r s) {i : C.hom g x} {j : C.hom u x}

noncomputable def part (h : S.globe g) (k : S.inert i) :=
  (d.atGlobe i h k).choose

theorem fits (h : S.globe g) (k : S.inert i) :
    Fits p (S.principal (C.mul i f)) (K.res i r)
      (L.res (S.embed (C.mul i f)) s) (d.part h k) :=
  (d.atGlobe i h k).choose_spec.1

theorem comp (h : S.globe g) (k : S.inert i) (v : S.globe u) (w : S.inert j)
    (b : C.hom g u) (e : C.mul b j = i) {a : C.hom (S.image (C.mul i f)) (S.image (C.mul j f))}
    (z : C.mul a (S.embed (C.mul j f)) = S.embed (C.mul i f)) :
    K.res a (d.part v w) = d.part h k := by
  refine (d.atGlobe i h k).choose_spec.2 _ ⟨?_,?_⟩
  · have t : C.mul (S.principal (C.mul i f)) a = C.mul b (S.principal (C.mul j f)) := by
      apply S.mono (S.spec (C.mul j f)).2.1
      rw [C.assoc,z,(S.spec _).2.2,C.assoc,(S.spec _).2.2,← C.assoc,e]
    rw [K.comp,t,← K.comp,(d.fits v w).1,K.comp,e]
  rw [p.natural,(d.fits v w).2,L.comp,z]

end Pieces
end Expansion
end WeakUnits.Theta
