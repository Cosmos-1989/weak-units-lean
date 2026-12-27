module
public import WeakUnits.GlobeRow

@[expose] public section

/-! # Existence, compatibility and uniqueness of a glued assignment -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

namespace Row
variable {B D : Shape C} (r : Row R E S n)

theorem exists_at (l : R.step.system.globe B) (f : Hom B S)
    (u : R.step.system.inert f) : ∃ z, r.At f z := by
  rcases globe_cases (S := R.system) B l with rfl|⟨x,h,rfl⟩
  · let i : Fin (S.len+1) := ⟨f.outer.first,Nat.lt_succ_of_le (f.outer.bound _ _)⟩
    exact ⟨r.pos i,(point_repr f).symm ▸ r.at_vertex i⟩
  obtain ⟨j,p,k,rfl⟩ := inert_single R.system u
  exact ⟨_,r.at_edge h j p k⟩

theorem unique_at {f : Hom B S} {z w : (E.obj B).obj n}
    (l : R.step.system.globe B) (u : R.step.system.inert f)
    (s : r.At f z) (t : r.At f w) : z = w := by
  rcases globe_cases (S := R.system) B l with rfl|⟨x,h,rfl⟩
  · let i : Fin (S.len+1) := ⟨f.outer.first,Nat.lt_succ_of_le (f.outer.bound _ _)⟩
    have a := ((wreath C).left f).trans (point_repr f)
    exact (E.ident z).symm.trans ((s.1 _ (R.step.system.inert_id _) i a).trans
      ((t.1 _ (R.step.system.inert_id _) i a).symm.trans (E.ident w)))
  obtain ⟨j,p,k,rfl⟩ := inert_single R.system u
  have a := (wreath C).left (edge j p)
  exact (E.ident z).symm.trans ((s.2 h _ (R.step.system.inert_id _) j p k a).trans
    ((t.2 h _ (R.step.system.inert_id _) j p k a).symm.trans (E.ident w)))

theorem restrict_at {f : Hom B S} {z : (E.obj B).obj n} (u : r.At f z)
    (p : Hom D B) (v : R.step.system.inert p) :
    r.At (mul p f) ((E.act p (R.step.mem p v)).app z) := by
  constructor
  · intro b h i e
    exact (E.comp b p (R.step.mem _ h) (R.step.mem _ v) z).trans
      (u.1 (mul b p) (R.step.system.inert_mul h v) i ((assoc b p f).trans e))
  intro x l b h j q k e
  exact (E.comp b p (R.step.mem _ h) (R.step.mem _ v) z).trans
    (u.2 l (mul b p) (R.step.system.inert_mul h v) j q k ((assoc b p f).trans e))

def join : Assignment R.step E S n where
  val l f k := (r.exists_at l f k).choose
  compat l h p f u v := r.unique_at h (R.step.system.inert_mul u v)
    (r.restrict_at (r.exists_at l f v).choose_spec p u)
    (r.exists_at h _ (R.step.system.inert_mul u v)).choose_spec

theorem vertexAt_join (i : Fin (S.len+1)) : r.join.vertexAt i = r.pos i :=
  r.unique_at (pt_globe _) (vertex_inert _ _ _) (r.exists_at (pt_globe _) (vertex S i.val (Nat.le_of_lt_succ i.isLt)) (vertex_inert _ _ _)).choose_spec
    (r.at_vertex i)

theorem strip_join (j : Fin S.len) : r.join.strip j = r.cell j :=
  Assignment.ext fun l p k => r.unique_at (edge_globe l) (edge_inert k)
    (r.exists_at (edge_globe l) (edge j p) (edge_inert k)).choose_spec
    (r.at_edge l j p k)

end Row

end Globes
end
end WeakUnits.Theta.Positive
