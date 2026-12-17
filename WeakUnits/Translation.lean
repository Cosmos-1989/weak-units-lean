module
public import Std

@[expose] public section

/-!
# Translation and the selector test

Work in the homotopy category of the realized hom objects. Composition
is in execution order. The proofs need no object-level choice of a strict
unit. The selector hypothesis is expressed by commuting triangles in this
category. Existence of a selector and the realization theorem remain inputs.
-/

namespace WeakUnits.Translation
universe u v w

/-- A category in execution order. In the application, arrows are classes of maps. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ x, Hom x x
  seq : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  id_seq : ∀ {x y} (a : Hom x y), seq (id x) a = a
  seq_id : ∀ {x y} (a : Hom x y), seq a (id y) = a
  assoc : ∀ {x y z t} (a : Hom x y) (b : Hom y z) (c : Hom z t),
    seq (seq a b) c = seq a (seq b c)

variable {C : Cat} {x y z : C.Obj}

/-- Invertibility in the category of maps. -/
def Iso (C : Cat) {x y : C.Obj} (f : C.Hom x y) : Prop :=
  ∃ g : C.Hom y x, C.seq f g = C.id x ∧ C.seq g f = C.id y

theorem id_iso (x : C.Obj) : Iso C (C.id x) :=
  ⟨C.id x,C.id_seq _,C.id_seq _⟩

theorem Iso.reverse {f : C.Hom x y} {g : C.Hom y x}
    (fg : C.seq f g = C.id x) (gf : C.seq g f = C.id y) : Iso C g :=
  ⟨f,gf,fg⟩

theorem Iso.compose {f : C.Hom x y} {g : C.Hom y z} (hf : Iso C f) (hg : Iso C g) :
    Iso C (C.seq f g) := by
  obtain ⟨a,fa,af⟩ := hf
  obtain ⟨b,gb,bg⟩ := hg
  refine ⟨C.seq b a,?_,?_⟩
  · rw [← C.assoc, C.assoc f, gb, C.seq_id, fa]
  · rw [← C.assoc, C.assoc b, af, C.seq_id, bg]

/-- Invertibility of a projection identifies the test on a span with that on its quotient. -/
theorem projection_iff (p : C.Hom x y) (f : C.Hom y z) (hp : Iso C p) :
    Iso C (C.seq p f) ↔ Iso C f := by
  refine ⟨fun h => ?_, hp.compose⟩
  obtain ⟨q,pq,qp⟩ := hp
  have u := (Iso.reverse pq qp).compose h
  rwa [← C.assoc,qp,C.id_seq] at u

/-- An idempotent endomorphism has a right inverse exactly when it is the identity. -/
theorem retract_idempotent (f : C.Hom x x) (h : C.seq f f = f) :
    (∃ r, C.seq r f = C.id x) ↔ f = C.id x := by
  refine ⟨?_, fun e => ⟨C.id x,(C.id_seq f).trans e⟩⟩
  rintro ⟨r,hr⟩
  calc
    f = C.seq (C.seq r f) f := by rw [hr,C.id_seq]
    _ = C.id x := by rw [C.assoc,h,hr]

/-- All tests for one idempotent candidate. The index includes both
left and right translations for every adjacent hom object. A selector
labels every span at once, so the quantifier is outside the tests. -/
structure Family (C : Cat) (I : Type w) (J : Type u) where
  obj : I → C.Obj
  translate : ∀ i, C.Hom (obj i) (obj i)
  idem : ∀ i, C.seq (translate i) (translate i) = translate i
  source : J → I → C.Obj
  proj : ∀ t i, C.Hom (source t i) (obj i)
  invertible : ∀ t i, Iso C (proj t i)
  strictMap : ∀ t i, C.Hom (source t i) (obj i)
  realizes : ∀ t i, strictMap t i = C.seq (proj t i) (translate i)

variable {I : Type w} {J : Type u} (D : Family C I J)

/-- Identity action follows already from invertibility of the translations. -/
theorem translation_iff_identity :
    (∀ i, Iso C (D.translate i)) ↔ ∀ i, D.translate i = C.id (D.obj i) := by
  constructor
  · intro h i
    obtain ⟨g,_,hg⟩ := h i
    exact (retract_idempotent _ (D.idem i)).mp ⟨g,hg⟩
  · intro h i
    rw [h]
    exact id_iso _

/-- A fixed selector passes all tests if and only if all actions are invertible. -/
theorem fixed_selector (t : J) :
    (∀ i, Iso C (D.strictMap t i)) ↔ ∀ i, Iso C (D.translate i) := by
  apply forall_congr'
  intro i
  rw [D.realizes]
  exact projection_iff _ _ (D.invertible t i)

/-- One successful selector forces every selector to work. Nonemptiness
is needed to recover the existential test from the universal one. -/
theorem selectors (existsSelector : Nonempty J) :
    ((∃ t, ∀ i, Iso C (D.strictMap t i)) ↔ ∀ i, Iso C (D.translate i)) ∧
    ((∀ t i, Iso C (D.strictMap t i)) ↔ ∀ i, D.translate i = C.id (D.obj i)) := by
  obtain ⟨t⟩ := existsSelector
  refine ⟨⟨?_, fun h => ⟨t,(fixed_selector D t).mpr h⟩⟩, ?_⟩
  · rintro ⟨u,h⟩
    exact (fixed_selector D u).mp h
  · rw [← translation_iff_identity]
    exact ⟨fun h => (fixed_selector D t).mp (h t),fun h u => (fixed_selector D u).mpr h⟩

end WeakUnits.Translation
