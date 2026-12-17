module
public import WeakUnits.SimplicialLevels
public import WeakUnits.StrictLocal

@[expose] public section

/-! # Recovering a parametrized labelling from its simplices -/
namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp PartialMap Sub)
variable {C : Cat} {X Y : Pre C} {Z K : SetPre C} {A B : Part Z}
    {P : Simp} {U V : Sub P} {n m : Nat}

def Transform.power (a : Transform X Y) (U : Sub P) :
    NatMap (Site.power X U) (Site.power Y U) where
  app l := PartialMap.post l (a.val _)
  natural f _ := PartialMap.ext fun _ _ => a.natural f _

namespace Site.Label

def atParam (a : Label A (power X U)) (t : P.obj n) (k : U.has t) : Label A (X.level n) where
  val s h := PartialMap.val (a.val s h) t k
  natural f s h := congrArg (fun p => PartialMap.val p t k) (a.natural f s h)

theorem param_natural (a : Label A (power X U)) (u : Arrow m n) (t : P.obj n) (k : U.has t) :
    a.atParam (P.act u t) (U.stable u k) = (a.atParam t k).post (X.operator u) :=
  Label.ext fun s h => PartialMap.natural (a.val s h) u t k

theorem param_ext {a b : Label A (power X U)}
    (e : ∀ {n} (t : P.obj n) (k : U.has t), a.atParam t k = b.atParam t k) : a = b :=
  Label.ext fun s h => PartialMap.ext fun t k => Label.at_eq (e t k) s h

def fromParams (p : ∀ {n} (t : P.obj n), U.has t → Label A (X.level n))
    (e : ∀ {m n} (u : Arrow m n) (t : P.obj n) (k : U.has t),
      p (P.act u t) (U.stable u k) = (p t k).post (X.operator u)) : Label A (power X U) where
  val s h :=
    { val := fun t k => (p t k).val s h
      natural := fun u t k => Label.at_eq (e u t k) s h }
  natural f s h := PartialMap.ext fun t k => (p t k).natural f s h

def discrete (p : Label A K) (U : Sub P) : Label A (power K.const U) where
  val s h := ⟨fun _ _ => p.val s h,fun _ _ _ => rfl⟩
  natural f s h := PartialMap.ext fun _ _ => p.natural f s h

end Site.Label

namespace Site.UniqueOn

theorem powered (u : UniqueOn K A B) (U : Sub P) : UniqueOn (power K.const U) A B := by
  refine ⟨u.inc,?_,fun p q e => Label.param_ext fun t k =>
    u.one (p.atParam t k) (q.atParam t k) (congrArg (fun a => Label.atParam a t k) e)⟩
  intro p
  have each {n} (t : P.obj n) (k : U.has t) := u.onto (p.atParam t k)
  refine ⟨Label.fromParams (X := K.const) (U := U) (fun t k => (each t k).choose) ?_,
    Label.param_ext fun t k => (each t k).choose_spec⟩
  intro m n f t k
  exact u.one _ _ ((each _ (U.stable f k)).choose_spec.trans
    ((p.param_natural f t k).trans (each t k).choose_spec.symm))

theorem exact_const (u : UniqueOn K A B) : Exact K.const A B := by
  refine ⟨u.inc,?_⟩
  intro P U V i a b e
  obtain ⟨c,h⟩ := (u.powered V).onto a
  exact ⟨c,h,(u.powered U).one _ _ ((congrArg (fun p => Label.post p (test _ i)) h).trans e)⟩

end Site.UniqueOn
end WeakUnits.Theta
