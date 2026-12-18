module
public import WeakUnits.Bisimplex
public import WeakUnits.FaceContraction

@[expose] public section

/-! # Bigraded labels determined by diagonal faces -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

open Horn
variable {S : Pasting.Sub (simplex n)} {u : Arrow k n} {v : Arrow m n}
noncomputable section

variable (p : PartialMap S (diag X))

theorem shared {w : Arrow n n} (_h : S.has w) (e : u.comp w = u) (g : v.comp w = v)
    {r : Arrow n n} (a : ∀ i hi, image u (r.atV i hi) ∨ image v (r.atV i hi)) :
    r.comp w = r := by
  apply Arrow.ext
  intro i hi
  have fixed {l} (t : Arrow l n) (s : t.comp w = t) (z) (hz : z ≤ n) (q : image t z) :
      w.atV z hz = z := by
    obtain ⟨j,hj,rfl⟩ := q
    exact congrArg (fun f : Arrow l n => f.atV j hj) s
  exact (a i hi).elim (fixed u e _ _) (fixed v g _ _)

theorem shared_value {w r : Arrow n n} (h : S.has w) (b : S.has r) (e : r.comp w = r)
    (s : u.comp r = u) (t : v.comp r = v) :
    read X u v (p.val r b) = read X u v (p.val w h) := by
  have a : p.val r b = read X r r (p.val w h) :=
    (p.val_eq _ (S.stable r h) e.symm).trans (p.natural r w h)
  rw [a,read_comp X u v r r (p.val w h),s,t]

def pairLabel (u : Arrow k n) (v : Arrow m n) (q : (joint S u).has v) :
    (X.obj k).obj m :=
  read X u v (p.val q.choose q.choose_spec.1)

theorem pairLabel_eq (q : (joint S u).has v) {w : Arrow n n} (h : S.has w)
    (e : u.comp w = u) (g : v.comp w = v) :
    pairLabel p u v q = read X u v (p.val w h) := by
  obtain ⟨r,a,s,t⟩ := factors u v
  have k := shared h e g a
  have b : S.has r := k ▸ (show S.has (r.comp w) from S.stable r h)
  obtain ⟨h',e',g'⟩ := q.choose_spec
  exact (shared_value p h' b (shared h' e' g' a) s t).symm.trans (shared_value p h b k s t)

theorem diagonal_value (h : S.has u) : pairLabel p u u (pair_self h) = p.val u h := by
  have t := (pair_self h).choose_spec
  exact (p.natural u _ t.1).symm.trans (p.val_eq _ h t.2.1)

end

end Bisimplex
end WeakUnits.Theta
