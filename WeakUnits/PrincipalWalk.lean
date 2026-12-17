module
public import WeakUnits.ComputadNerve

@[expose] public section

/-! # Lifting subdivisions over the fixed vertices of the principal arrow -/
namespace WeakUnits.Interval
open Rewriting Theta Enriched
variable {C E : Type} {B : Category C} {S : Cat} {A : Enriched S}
  {G : Incidence E} {L : A.Boundary G} {X : Shape S} {i j : G.Obj}

structure Reads (B : Category C) (E : Type) where
  word : C → List E
  unit : ∀ x, word (B.unit x) = []
  seq : ∀ {a b c}, B.Seq a b c → word c = word a ++ word b

namespace Reads
variable {n : Nat} (R : Reads B E) (q : Chain B n)

def before (k) (a : k ≤ n) := R.word (q.part 0 k (Nat.zero_le _) a)
def after (k) (a : k ≤ n) := R.word (q.part k n a (Nat.le_refl _))

theorem total (k a) : R.word q.total = R.before q k a ++ R.after q k a :=
  R.seq (q.cut k a)

theorem next (k : Fin n) :
    R.before q (k.val+1) k.isLt =
      R.before q k.val (Nat.le_of_lt k.isLt) ++ R.word (q.edge k) :=
  R.seq (q.join _ _ _ _ _ _)

theorem mark (w : G.Walk i (R.word q.total) j) :
    ∃ v : ∀ k, k ≤ n → G.Obj, v 0 (Nat.zero_le _) = i ∧ v n (Nat.le_refl _) = j ∧
      ∀ k : Fin n, G.Walk (v k.val (Nat.le_of_lt k.isLt)) (R.word (q.edge k))
        (v (k.val+1) k.isLt) := by
  have h (k a) : ∃ u, G.Walk i (R.before q k a) u ∧ G.Walk u (R.after q k a) j :=
    Incidence.Walk.split ((R.total q k a) ▸ w)
  let v k a := (h k a).choose
  have f (k a) : G.Walk i (R.before q k a) (v k a) := (h k a).choose_spec.1
  refine ⟨v,?_,(f n (Nat.le_refl _)).dst_eq w,?_⟩
  · have z := f 0 (Nat.zero_le _)
    rw [before,Chain.vertices,R.unit] at z
    exact (Incidence.Walk.empty.mp z).symm
  intro k
  have g := f (k.val+1) k.isLt
  rw [R.next _ k] at g
  obtain ⟨u,d,b⟩ := g.split
  exact (d.dst_eq (f k.val _)) ▸ b

theorem lift (p : A.Panel X) (t : Chain B X.len)
    (h : ∀ k, R.word (t.edge k) = L.word (p.col k))
    (w : G.Walk i (R.word t.total) j) :
    ∃ u : L.Based X, u.data = p ∧ u.src = i ∧ u.dst = j := by
  obtain ⟨v,a,b,e⟩ := R.mark _ w
  exact ⟨⟨p,v,fun k => (h k) ▸ e k⟩,rfl,a,b⟩

theorem walk (p : L.Based X) (t : Chain B X.len)
    (h : ∀ k, R.word (t.edge k) = L.word (p.data.col k)) :
    G.Walk p.src (R.word t.total) p.dst := by
  have f (k a) : G.Walk p.src (R.before t k a) (p.vertex k a) := by
    induction k with
    | zero =>
      rw [before,Chain.vertices,R.unit]
      exact .nil _
    | succ k ih =>
      rw [R.next t ⟨k,a⟩,h]
      exact (ih _).append (p.legal ⟨k,a⟩)
  exact f _ _

end Reads
end WeakUnits.Interval
