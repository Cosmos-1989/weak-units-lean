module
public import WeakUnits.GlobeColumns

@[expose] public section

/-! # The two possible forms of an inert globe in a wreath -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

structure Row (R : Faces W) (E : Space W.step) (S : Shape C) (n : Nat) where
  pos : Fin (S.len+1) → (Boundary.tip E).obj n
  cell : ∀ j, Assignment R (SpaceEdge E) (S.slot j) n
  left : ∀ j {g} (l : R.system.globe g) (f : C.hom g (S.slot j)) (u : R.system.inert f),
    (E.act (Strings.source g) (vertex_mem W _ _)).app ((cell j).val l f u) = pos j.castSucc
  right : ∀ j {g} (l : R.system.globe g) (f : C.hom g (S.slot j)) (u : R.system.inert f),
    (E.act (target g) (vertex_mem W _ _)).app ((cell j).val l f u) = pos j.succ

namespace Row
variable {B : Shape C} (r : Row R E S n)

def At (f : Hom B S) (z : (E.obj B).obj n) : Prop :=
  (∀ (b : Hom (pt C) B) (h : R.step.system.inert b) (i : Fin (S.len+1)),
    mul b f = vertex S i.val (Nat.le_of_lt_succ i.isLt) →
    (E.act b (R.step.mem b h)).app z = r.pos i) ∧
  (∀ {x} (l : R.system.globe x) (b : Hom (susp x) B) (h : R.step.system.inert b)
      (j : Fin S.len) (p : C.hom x (S.slot j)) (u : R.system.inert p),
    mul b f = edge j p → (E.act b (R.step.mem b h)).app z = (r.cell j).val l p u)

theorem at_vertex (i : Fin (S.len+1)) : r.At (vertex S i.val (Nat.le_of_lt_succ i.isLt))
    (r.pos i) := by
  constructor
  · intro b h j e
    have m : b = unit (pt C) := (wreath C).unique b |>.trans ((wreath C).unique _).symm
    have d : i = j := Fin.ext (congrArg (fun v : Hom (pt C) S => v.outer.first) e)
    subst b
    subst j
    exact E.ident _
  intro x l b h
  exact (Probes.Spine.no_positive b (R.step.mem _ h).1 (Nat.lt_succ_self 0)).elim

theorem same_edge {j i : Fin S.len} {p : C.hom x (S.slot j)} {q : C.hom x (S.slot i)}
    (e : edge j p = edge i q) : j = i :=
  Fin.ext (congrArg (fun v : Hom (susp x) S => v.outer.first) e)

theorem inner_one {j : Fin S.len} {p q : C.hom x (S.slot j)}
    (e : edge j p = edge j q) : p = q :=
  GlobeTest.faithful (Probes.Spine.column_mono j
    ((up_column j p).trans (e.trans (up_column j q).symm)))

theorem at_edge (l : R.system.globe x) (j : Fin S.len)
    (f : C.hom x (S.slot j)) (k : R.system.inert f) :
    r.At (edge j f) ((r.cell j).val l f k) := by
  constructor
  · intro b h i e
    have v : b.outer.first ≤ 1 := b.outer.bound 0 _
    rcases Nat.eq_zero_or_pos b.outer.first with s|s
    · obtain rfl : b = Strings.source x := point_one s
      have d : j.castSucc = i := Fin.ext (congrArg (fun v : Hom (pt C) S =>
        v.outer.first) ((edge_left j f).symm.trans e))
      exact (r.left j l f k).trans (congrArg r.pos d)
    obtain rfl : b = target x := point_one (Nat.le_antisymm v s)
    have d : j.succ = i := Fin.ext (congrArg (fun v : Hom (pt C) S =>
      v.outer.first) ((edge_right j f).symm.trans e))
    exact (r.right j l f k).trans (congrArg r.pos d)
  intro y m b h i p u e
  obtain ⟨a,q,d,rfl⟩ := inert_single R.system h
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have a := single (x := y) (y := x) q
  have b := (up_edge q j f).symm.trans ((congrArg
    (fun v : Hom (susp y) (susp x) => mul v (edge j f)) a.symm).trans e)
  obtain rfl := same_edge b
  exact (Probes.action_eq E _ (up_mem (R.mem q d)) a _).trans
    (((r.cell _).compat l m q f d k).trans ((r.cell _).at_eq (inner_one b)))

end Row

end Globes
end
end WeakUnits.Theta.Positive
