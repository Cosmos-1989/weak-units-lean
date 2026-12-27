module
public import WeakUnits.FreeStrictExtension
public import WeakUnits.KanMonos

@[expose] public section

/-! # Site-independent tests for strict extensions and Segal pasting -/
namespace WeakUnits.Theta
open Site
noncomputable section
namespace GlobularTest
variable {C : Cat} {S : Support C} {L H K : SetPre C}
    {I : Type} {w z : C.Obj} {n : Nat}
/-- Membership in the union of all inert globes. -/
def Core (S : Support C) (z : C.Obj) (A : Part (yo z)) : Prop :=
  ∀ {x} (f : C.hom x z), A.has f ↔
    ∃ y, ∃ a : C.hom x y, ∃ b : C.hom y z, S.globe y ∧ S.inert b ∧ C.mul a b = f

def Strict (S : Support C) (K : SetPre C) : Prop :=
  ∀ z A, Core S z A → UniqueOn K A (full _)

def Local (S : Support C) (T : Pre C) : Prop :=
  InjectiveFor Pasting.WeakMap T ∧ ∀ z A, Core S z A → Exact T A (full _)

/-- The comparison source is identified pointwise. On each shape it
consists of the old sections and one new section for each generator
and active map into the generating globe. -/
structure Pastes (S : Support C) (w : C.Obj) (l : NatMap L H) (t : I → H.obj w) : Prop where
  lower : ∀ x, Function.Injective (@l.app x)
  boundary : ∀ {x} i (f : C.hom x w),
    (∃ a, l.app a = H.res f (t i)) ↔ ¬ S.active f
  separate : ∀ {x} i j (f g : C.hom x w), S.active f → S.active g →
    H.res f (t i) = H.res g (t j) → i = j ∧ f = g
  segal : ∃ A : Part H,
    (∀ {x} (s : H.obj x), A.has s ↔
      (∃ a, l.app a = s) ∨ (∃ i, ∃ f : C.hom x w, H.res f (t i) = s)) ∧
    ∀ T, Local S T → Exact T A (full _)

/-- A universal extension among all strict Segal presheaves on the site. -/
structure Free (d : GlobeFaces S z w) (l : NatMap L H) (t : I → H.obj w)
    (a : I → Bool → L.obj z) : Prop where
  strict : Strict S H
  sides : ∀ i e, H.res (d.face e) (t i) = l.app (a i e)
  universal : ∀ {M}, Strict S M →
    ∀ (p : NatMap L M) (b : I → M.obj w), (∀ i e, M.res (d.face e) (b i) = p.app (a i e)) →
    ∃ q : NatMap H M, (∀ {x} (v : L.obj x), q.app (l.app v) = p.app v) ∧
      (∀ i, q.app (t i) = b i) ∧ ∀ r : NatMap H M,
      (∀ {x} (v : L.obj x), r.app (l.app v) = p.app v) → (∀ i, r.app (t i) = b i) → r = q

theorem core_eq {A : Part (yo z)} (h : Core S z A) : A = S.core z :=
  Part.ext fun f => (h f).trans (S.core_iff f).symm

theorem strict_iff : Strict S K ↔ StrictSegal S K :=
  ⟨fun h z => h z _ fun f => S.core_iff f,fun h z _ a => (core_eq a).symm ▸ h z⟩

theorem local_iff {T : Pre C} : Local S T ↔ SegalFibrant S T := by
  refine ⟨fun h => ⟨(Pasting.injective_iff _).mp h.1,fun z => ?_⟩,
    fun h => ⟨(Pasting.injective_iff _).mpr h.injective,fun z _ a =>
      (core_eq a).symm ▸ h.locality z⟩⟩
  exact (exact_mapping _).mp (h.2 z _ fun f => S.core_iff f)

end GlobularTest
end
end WeakUnits.Theta
