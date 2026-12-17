module
public import WeakUnits.EmptyStrings

@[expose] public section

/-! # The zero two-cell locus is exactly the path nerve pulled back from Θ₁ -/
namespace WeakUnits.Rewriting.Computad
open Interval Theta Stack Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {X Y : Stack.Board}

namespace Face₂
variable (p : C.Face₂ X)

theorem walk_base (i j a b) :
    C.graph.Walk (p.vertex i (Nat.le_trans a b)) (Cell.src (p.panel.base.part i j a b))
      (p.vertex j b) := by
  induction a with
  | refl =>
    rw [Chain.vertices]
    exact .nil _
  | @step j a ih =>
    rw [← (p.panel.base.join i j (j+1) a (Nat.le_succ _) b).2]
    change C.graph.Walk _ (Cell.src (Cell.tensor _ (p.panel.base.edge ⟨j,b⟩))) _
    erw [Cell.src_tensor,Label.base_edge]
    exact (ih (Nat.le_of_lt b)).append (p.legal ⟨j,b⟩)

noncomputable def chain : Chain C.graph.paths X.len where
  part i j a b := ⟨_,_,_,p.walk_base i j a b⟩
  idle i b := by
    apply Incidence.idle_iff.mpr
    change Cell.src (p.panel.base.part i i _ b) = []
    rw [Chain.vertices]
    rfl
  join i j k a b c := by
    refine ⟨rfl,(C.graph.multiply_eq rfl).trans (Incidence.Arrow.ext rfl rfl ?_)⟩
    exact (Cell.src_tensor _ _).symm.trans (congrArg Cell.src (p.panel.base.join i j k a b c).2)

theorem chain_word (i) : (p.chain.edge i).word = Cell.src (p.panel.string i).total :=
  congrArg Cell.src (p.panel.base_edge i)

theorem chain_pull (q : C.Face₂ Y) (h : Cell.count q.panel.base.total = 0) (f : Hom X Y) :
    chain (C := C) (Based.res f q) = q.chain.res f.outer := by
  apply Chain.ext
  intro i j a b
  refine Incidence.Arrow.ext rfl rfl ?_
  exact congrArg (fun s : Chain (free P).row X.len => Cell.src (s.part i j a b))
    (q.panel.flat_base (planeLength P) ((empty_plane q.panel).mp h) f)

theorem flat_unique {p q : C.Face₂ X} (h : Cell.count p.panel.base.total = 0)
    (k : Cell.count q.panel.base.total = 0) (e : p.chain = q.chain) : p = q := by
  have u := (empty_plane p.panel).mp h
  have v := (empty_plane q.panel).mp k
  refine Based.same ?_ 0 (Nat.zero_le _) (congrArg (fun s => (Chain.total s).src) e)
  refine Label.flat_ext (p := p.panel) (q := q.panel) (planeLength P) u v (Chain.eq_edge ?_ rfl)
  intro i
  rw [Label.base_edge,Label.base_edge,(Cell.zero_iff _).mp (u i),(Cell.zero_iff _).mp (v i)]
  exact congrArg Cell.id ((p.chain_word i).symm.trans
    ((congrArg (fun s => (Chain.edge s i).word) e).trans (q.chain_word i)))

variable (C X)
noncomputable def flat (p : Chain C.graph.paths X.len) : C.Face₂ X where
  data :=
    { obj := fun _ _ => ()
      col := fun i => Chain.point (free P).vertical (p.edge i).word (Shape.len (X.slot i))
      src := fun _ => rfl
      dst := fun _ => rfl }
  vertex := p.vertex
  legal i := by
    have h := (p.edge i).walk
    rw [← p.edge_src i,← p.edge_dst i]
    exact h

theorem flat_zero (a : Chain C.graph.paths X.len) :
    Cell.count (flat C X a).panel.base.total = 0 :=
  (empty_plane _).mpr fun _ => rfl

theorem flat_chain (a : Chain C.graph.paths X.len) : (flat C X a).chain = a := by
  apply Chain.eq_edge
  · intro i
    exact Incidence.Arrow.ext (a.edge_src _).symm (a.edge_dst _).symm ((flat C X a).chain_word i)
  exact a.total_src.symm

end Face₂

open Site
variable (C)
noncomputable def project₂ : NatMap C.grade₂.lower.asPre
    (C.graph.nerve₁.pull (Reduction.top 1).r) where
  app s := Face₂.chain (C := C) s.val
  natural f s := Face₂.chain_pull (C := C) s.val s.property f

noncomputable def lowerIso₂ : SetIso C.grade₂.lower.asPre
    (C.graph.nerve₁.pull (Reduction.top 1).r) :=
  C.project₂.iso (fun _ {p q} h => Subtype.ext (Face₂.flat_unique (C := C) p.property q.property h))
    (fun x a => ⟨⟨_,Face₂.flat_zero C x a⟩,Face₂.flat_chain C x a⟩)

end WeakUnits.Rewriting.Computad
