module
public import WeakUnits.WreathGate

@[expose] public section

/-! # Compatible labels on vertices and suspended sieves -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

noncomputable def homs (K : SetPre (wreath C)) := K.pull (suspension C)

def src (K : SetPre (wreath C)) {x : C.Obj} (t : (homs K).obj x) := K.res (source x) t
def dst (K : SetPre (wreath C)) {x : C.Obj} (t : (homs K).obj x) := K.res (target x) t

theorem src_res (f : C.hom x y) (t : (homs K).obj y) :
    src K ((homs K).res f t) = src K t :=
  (K.comp (source x) (up f) _).trans (congrArg (fun g => K.res g _) (point_one rfl))

theorem dst_res (f : C.hom x y) (t : (homs K).obj y) :
    dst K ((homs K).res f t) = dst K t :=
  (K.comp (target x) (up f) _).trans (congrArg (fun g => K.res g _) (point_one rfl))

structure Chart (K : SetPre (wreath C)) (R : Columns X) where
  obj : ∀ i, i ≤ X.len → K.obj (pt C)
  col : ∀ i, Label (R i) (homs K)
  left : ∀ {x} i (g : C.hom x (X.slot i)) h, src K ((col i).val g h) = obj i.val (Nat.le_of_lt i.isLt)
  right : ∀ {x} i (g : C.hom x (X.slot i)) h, dst K ((col i).val g h) = obj (i.val+1) i.isLt

variable {R : Columns X}

namespace Chart
variable (p : Chart K R)

inductive Reads (p : Chart K R) : ∀ {Y : Shape C}, Hom Y X → K.obj Y → Prop
  | node {Y : Shape C} (i : Nat) (hi : i ≤ X.len) :
      Reads p (atVertex Y i hi) (K.res ((wreath C).last Y) (p.obj i hi))
  | slot {Y : Shape C} {x : C.Obj} (j : Fin X.len) (e : C.hom x (X.slot j))
      (h : (R j).has e) (a : Hom Y (susp x)) :
      Reads p (mul a (edge j e)) (K.res a ((p.col j).val e h))

theorem pre {f : Hom Y X} {t : K.obj Y} (h : p.Reads f t) (a : Hom Z Y) :
    p.Reads (mul a f) (K.res a t) := by
  cases h with
  | node i hi =>
    rw [before_vertex]
    erw [K.comp,(wreath C).unique ((wreath C).mul a ((wreath C).last Y))]
    exact .node _ _
  | slot j e h g =>
    erw [K.comp,← assoc]
    exact .slot _ _ _ _

theorem covered (f : Hom Y X) (h : (cover R).has f) : ∃ t, p.Reads f t := by
  rcases h with ⟨i,hi,rfl⟩|⟨j,x,e,u,g,rfl⟩
  · exact ⟨_,.node i hi⟩
  exact ⟨_,.slot j e u g⟩

theorem index {i j} {hi hj} (e : i = j) : p.obj i hi = p.obj j hj := by cases e; rfl

theorem read_vertex {f : Hom Y X} {t : K.obj Y} (h : p.Reads f t)
    (e : f.outer.last = f.outer.first) :
    t = K.res ((wreath C).last Y) (p.obj f.outer.first (f.outer.bound _ _)) := by
  cases h with
  | node => rfl
  | slot j g u a =>
    have k : a.outer.last = a.outer.first := Nat.add_left_cancel (n := j.val) e
    have b : a.outer.first ≤ 1 := a.outer.bound _ _
    have m := constant_iff a k
    rcases Nat.eq_zero_or_pos a.outer.first with w|w
    · have t : a = mul ((wreath C).last Y) (source _) :=
        m.trans (congrArg (fun v => mul _ v) (point_one w))
      have eq : (mul a (edge j g)).outer.first = j.val :=
        congrArg (j.val + ·) w
      have g₀ := p.left j g u
      exact (congrArg (fun v => K.res v _) t).trans ((K.comp _ _ _).symm.trans
        (congrArg (K.res _) (g₀.trans (p.index eq.symm))))
    have w' := Nat.le_antisymm b w
    have t : a = mul ((wreath C).last Y) (target _) :=
      m.trans (congrArg (fun v => mul _ v) (point_one w'))
    have eq : (mul a (edge j g)).outer.first = j.val+1 := congrArg (j.val + ·) w'
    exact (congrArg (fun v => K.res v _) t).trans ((K.comp _ _ _).symm.trans
      (congrArg (K.res _) ((p.right j g u).trans (p.index eq.symm))))

theorem read_edge {f : Hom Y X} {t : K.obj Y} (h : p.Reads f t)
    {i j} (u : Cross f.outer i j) :
    ∃ a, t = K.res (gate Y i) ((p.col j).val (f.inner i j u) a) := by
  cases h with
  | node => exact (Nat.not_lt_of_ge u.1 u.2).elim
  | slot l e w g =>
    obtain ⟨rfl,k⟩ := across_edge (e := e) (g := g) u
    have r := edge_value (e := e) (g := g) u k
    have m := (R l).stable (g.inner i _ k) w
    have b := (congrArg (R l).has r).mpr m
    refine ⟨b,?_⟩
    have t := ((p.col l).congr b m r).trans ((p.col l).natural _ _ w)
    exact ((congrArg (fun a => K.res a _) (gate_factor g k)).symm.trans
      (K.comp _ _ _).symm).trans (congrArg _ t.symm)

theorem one {f : Hom Y X} {s t : K.obj Y} (h : p.Reads f s) (k : p.Reads f t) : s = t := by
  by_cases v : f.outer.last = f.outer.first
  · exact (p.read_vertex h v).trans (p.read_vertex k v).symm
  obtain ⟨_,_,u⟩ := hit f v
  exact (p.read_edge h u).choose_spec.trans (p.read_edge k u).choose_spec.symm

noncomputable def label : Label (cover R) K where
  val f h := (p.covered f h).choose
  natural g f h := p.one (p.covered _ ((cover R).stable g h)).choose_spec (p.pre (p.covered f h).choose_spec g)

theorem values {f : Hom Y X} {t} (h : p.Reads f t) (u : (cover R).has f) :
    p.label.val f u = t := p.one (p.covered f u).choose_spec h

theorem obj_val (i hi) :
    p.label.val (vertex X i hi) (contains_vertex _ _) = p.obj i hi := by
  have h : p.Reads (vertex X i hi) (p.obj i hi) := by
    have h := Reads.node (Y := pt C) (p := p) i hi
    have e : (wreath C).last (pt C) = (wreath C).unit (pt C) := ((wreath C).unique _).symm
    unfold atVertex at h
    erw [e,Theta.left,K.ident] at h
    exact h
  exact p.values h _

theorem col_val (j : Fin X.len) (e : C.hom x (X.slot j)) (k : (R j).has e) :
    p.label.val (edge j e) (contains_edge _ _ k) = (p.col j).val e k := by
  have h : p.Reads (edge j e) ((p.col j).val e k) := by
    have h := Reads.slot (p := p) j e k (unit _)
    erw [Theta.left,K.ident] at h
    exact h
  exact p.values h _

end Chart
end WeakUnits.Theta.Strings
