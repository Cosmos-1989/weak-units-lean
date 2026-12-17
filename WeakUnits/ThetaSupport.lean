module
public import WeakUnits.Theta

@[expose] public section

/-!
# Least embedded subpastings

An inert arrow is a consecutive inclusion with inert inner components.
An active arrow preserves both endpoints and is active on every traversed
slot. We work on the skeleton, so two choices of the least subpasting
agree on the nose. The recursive construction for all Θₙ is in
ThetaSupportWreath.
-/
namespace WeakUnits.Theta

/-- The properties of active and inert maps used to attach proper parts.
The size counts the slots at all levels. Globes include the point. -/
structure Support (C : Cat) where
  active : ∀ {x y}, C.hom x y → Prop
  inert : ∀ {x y}, C.hom x y → Prop
  globe : C.Obj → Prop
  size : C.Obj → Nat
  active_id : ∀ x, active (C.unit x)
  inert_id : ∀ x, inert (C.unit x)
  active_mul : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    active a → active b → active (C.mul a b)
  inert_mul : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    inert a → inert b → inert (C.mul a b)
  inert_cancel : ∀ {x y z} {a : C.hom x y} {b : C.hom y z},
    inert b → inert (C.mul a b) → inert a
  mono : ∀ {x y z} {b : C.hom y z}, inert b → ∀ {a a' : C.hom x y},
    C.mul a b = C.mul a' b → a = a'
  factor : ∀ {x z} (f : C.hom x z), ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
    active a ∧ inert b ∧ C.mul a b = f
  lift : ∀ {x y z t} {a : C.hom x y} {b : C.hom z t}, active a → inert b →
    ∀ {f : C.hom x z} {g : C.hom y t}, C.mul f b = C.mul a g →
      ∃ d, C.mul a d = f ∧ C.mul d b = g
  subglobe : ∀ {x y} {b : C.hom x y}, inert b → globe y → globe x
  le : ∀ {x y} {b : C.hom x y}, inert b → size x ≤ size y
  rigid : ∀ {x y} {b : C.hom x y}, inert b → size x = size y → x = y ∧ HEq b (C.unit x)

namespace Support
variable {C : Cat} (S : Support C) {x y z t : C.Obj}

/-- An active factorization is initial among factorizations through
inert maps. The mediating map is itself an embedded inclusion. -/
theorem least {a : C.hom x y} {b : C.hom y t} {f : C.hom x z} {g : C.hom z t}
    (ha : S.active a) (hb : S.inert b) (hg : S.inert g)
    (e : C.mul a b = C.mul f g) :
    ∃ d : C.hom y z, S.inert d ∧ C.mul a d = f ∧ C.mul d g = b ∧
      ∀ d' : C.hom y z, C.mul d' g = b → d' = d := by
  obtain ⟨d,ad,dg⟩ := S.lift ha hg e.symm
  exact ⟨d,S.inert_cancel hg (dg.symm ▸ hb),ad,dg,fun _ h => S.mono hg (h.trans dg.symm)⟩

theorem unique {a : C.hom x y} {b : C.hom y t} {f : C.hom x z} {g : C.hom z t}
    (ha : S.active a) (hb : S.inert b) (hf : S.active f) (hg : S.inert g)
    (e : C.mul a b = C.mul f g) :
    y = z ∧ HEq a f ∧ HEq b g := by
  obtain ⟨d,hd,ad,dg,_⟩ := S.least ha hb hg e
  obtain ⟨d',hd',_⟩ := S.least hf hg hb e.symm
  obtain ⟨rfl,h⟩ := S.rigid hd (Nat.le_antisymm (S.le hd) (S.le hd'))
  cases eq_of_heq h
  rw [C.right] at ad
  rw [C.left] at dg
  exact ⟨rfl,heq_of_eq ad,heq_of_eq dg.symm⟩

/-- Chosen principal image of a section. -/
noncomputable def image (f : C.hom x z) : C.Obj := Classical.choose (S.factor f)
noncomputable def principal (f : C.hom x z) : C.hom x (S.image f) :=
  Classical.choose (Classical.choose_spec (S.factor f))
noncomputable def embed (f : C.hom x z) : C.hom (S.image f) z :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (S.factor f)))

theorem spec (f : C.hom x z) :
    S.active (S.principal f) ∧ S.inert (S.embed f) ∧ C.mul (S.principal f) (S.embed f) = f :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (S.factor f)))

theorem image_factor {a : C.hom x y} {b : C.hom y z}
    (ha : S.active a) (hb : S.inert b) :
    S.image (C.mul a b) = y ∧ HEq (S.principal (C.mul a b)) a ∧ HEq (S.embed (C.mul a b)) b := by
  obtain ⟨u,v,e⟩ := S.spec (C.mul a b)
  exact S.unique u v ha hb e

theorem image_le (f : C.hom x z) : S.size (S.image f) ≤ S.size z :=
  S.le (S.spec f).2.1

/-- Pullback of a section by any operator can only shrink its support. -/
theorem pre (a : C.hom x y) (b : C.hom y z) :
    ∃ d : C.hom (S.image (C.mul a b)) (S.image b),
      S.inert d ∧ C.mul d (S.embed b) = S.embed (C.mul a b) := by
  obtain ⟨u,v,e⟩ := S.spec (C.mul a b)
  obtain ⟨_,w,k⟩ := S.spec b
  obtain ⟨d,hd,_,eq,_⟩ := S.least u v w
    (e.trans ((C.assoc a (S.principal b) (S.embed b)).trans
      (congrArg (C.mul a) k)).symm)
  exact ⟨d,hd,eq⟩

theorem pre_le (a : C.hom x y) (b : C.hom y z) :
    S.size (S.image (C.mul a b)) ≤ S.size (S.image b) := by
  obtain ⟨_,h,_⟩ := S.pre a b
  exact S.le h

/-- Active precomposition leaves the principal image unchanged. -/
theorem pre_active {a : C.hom x y} (ha : S.active a) (b : C.hom y z) :
    S.image (C.mul a b) = S.image b ∧ HEq (S.embed (C.mul a b)) (S.embed b) := by
  obtain ⟨u,v,e⟩ := S.spec (C.mul a b)
  obtain ⟨p,q,r⟩ := S.spec b
  obtain ⟨h,_,k⟩ := S.unique u v (S.active_mul ha p) q
    (e.trans ((C.assoc a _ _).trans (congrArg (C.mul a) r)).symm)
  exact ⟨h,k⟩

theorem post_inert (a : C.hom x y) {b : C.hom y z} (hb : S.inert b) :
    S.image (C.mul a b) = S.image a ∧ HEq (S.embed (C.mul a b)) (C.mul (S.embed a) b) := by
  obtain ⟨u,v,e⟩ := S.spec (C.mul a b)
  obtain ⟨p,q,r⟩ := S.spec a
  obtain ⟨h,_,k⟩ := S.unique u v p (S.inert_mul q hb)
    (e.trans (((C.assoc _ _ b).symm).trans (congrArg (fun l => C.mul l b) r)).symm)
  exact ⟨h,k⟩

theorem active_iff (f : C.hom x z) :
    S.active f ↔ S.size (S.image f) = S.size z := by
  constructor
  · intro h
    have e := (S.image_factor h (S.inert_id z)).1
    rw [C.right] at e
    exact congrArg _ e
  · intro e
    obtain ⟨y,a,b,ha,hb,eq⟩ := S.factor f
    subst f
    rw [(S.image_factor ha hb).1] at e
    obtain ⟨rfl,k⟩ := S.rigid hb e
    cases eq_of_heq k
    rwa [C.right]

theorem core_iff (f : C.hom x z) :
    S.globe (S.image f) ↔ ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z),
      S.globe y ∧ S.inert b ∧ C.mul a b = f := by
  constructor
  · exact fun h => ⟨_,_,_,h,(S.spec f).2⟩
  · rintro ⟨y,a,b,g,h,rfl⟩
    rw [(S.post_inert a h).1]
    exact S.subglobe (S.spec a).2.1 g

end Support
end WeakUnits.Theta
