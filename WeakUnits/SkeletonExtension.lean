module
public import WeakUnits.SkeletonCells

@[expose] public section

/-! # Compatible choices on the skeleta of any simplicial set -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
open Theta.Collapse.Wreath

structure Bundle (X : Simp) where
  data : ∀ {n}, X.obj n → Type
  link : ∀ {m n}, Arrow m n → ∀ (a : X.obj n) (b : X.obj m), data a → data b → Prop

namespace Bundle
variable {D : Bundle X}

structure Choice (D : Bundle X) (U : Sub X) where
  val : ∀ {n} (a : X.obj n), U.has a → D.data a
  ok : ∀ {m n} (v : Arrow m n) (a : X.obj n) (h : U.has a),
    D.link v a (X.act v a) (val a h) (val _ (U.stable v h))

structure Chart (q : D.Choice (sk X n)) (a : X.obj n) where
  val : ∀ {m} (u : Arrow m n), D.data (X.act u a)
  bound : ∀ {m} (u : Arrow m n) (h : (sk X n).has (X.act u a)), val u = q.val _ h
  ok : ∀ {l m} (v : Arrow l m) (u : Arrow m n),
    D.link v (X.act u a) (X.act (v.comp u) a) (val u) (val (v.comp u))

def Fills (D : Bundle X) :=
  ∀ {n} (q : D.Choice (sk X n)) (a : X.obj n), ¬ (sk X n).has a → Nonempty (Chart q a)

variable (q : D.Choice (sk X n))

def Eligible (f : D.Fills) (t : X.obj m) (x : D.data t) : Prop :=
  (∀ h, x = q.val t h) ∧
  ∀ (a : X.obj n) (u : Arrow m n) (h : ¬ (sk X n).has a), X.act u a = t →
    HEq x ((Classical.choice (f q a h)).val u)

theorem exists_val (f : D.Fills) (t : X.obj m) (h : (sk X (n+1)).has t) :
    ∃ x, Eligible q f t x := by
  by_cases p : (sk X n).has t
  · refine ⟨q.val t p,fun _ => rfl,?_⟩
    rintro a u g rfl
    exact heq_of_eq ((Classical.choice (f q a g)).bound u p).symm
  obtain ⟨a,u,g,_,rfl⟩ := generate h p
  refine ⟨(Classical.choice (f q a g)).val u,fun k => (p k).elim,?_⟩
  intro b v k e
  obtain ⟨rfl,rfl⟩ := unique p e.symm
  rfl

noncomputable def advance (f : D.Fills) : D.Choice (sk X (n+1)) where
  val t h := (exists_val q f t h).choose
  ok := by
    intro m k v t h
    by_cases p : (sk X n).has t
    · rw [(exists_val q f _ h).choose_spec.1 p,
        (exists_val q f _ ((sk X (n+1)).stable v h)).choose_spec.1 ((sk X n).stable v p)]
      exact q.ok v t p
    obtain ⟨a,u,g,_,rfl⟩ := generate h p
    have b {s : X.obj m} (w : (sk X (n+1)).has s) (e : X.act (v.comp u) a = s) :
        D.link v (X.act u a) s (exists_val q f _ h).choose (exists_val q f s w).choose := by
      subst s
      rw [eq_of_heq ((exists_val q f _ h).choose_spec.2 a u g rfl),
        eq_of_heq ((exists_val q f _ w).choose_spec.2 a (v.comp u) g rfl)]
      exact (Classical.choice (f q a g)).ok v u
    exact b ((sk X (n+1)).stable v h) (X.comp v u a).symm

end Bundle
end Skeleta
end WeakUnits.Pasting
