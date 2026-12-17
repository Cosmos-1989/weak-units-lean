module
public import WeakUnits.Walks
public import WeakUnits.MaximalBase

@[expose] public section

/-! # The length and cut geometry of typed words -/
namespace WeakUnits.Rewriting.Incidence
open Interval
variable {E : Type} (G : Incidence E)

noncomputable def multiply (a b : Arrow G) : Arrow G := by
  classical
  exact if h : a.dst = b.src then a.comp b h else a

theorem multiply_eq {a b : Arrow G} (h : a.dst = b.src) :
    G.multiply a b = a.comp b h := by unfold multiply; exact dite_eq_left h

noncomputable def paths : Category (Arrow G) where
  Obj := G.Obj
  src := Arrow.src
  dst := Arrow.dst
  unit := Arrow.id
  mul := G.multiply
  src_unit _ := rfl
  dst_unit _ := rfl
  source h := by rw [G.multiply_eq h]; rfl
  target h := by rw [G.multiply_eq h]; rfl
  left a := (G.multiply_eq (a := Arrow.id a.src) (b := a) rfl).trans a.left
  right a := (G.multiply_eq (a := a) (b := Arrow.id a.dst) rfl).trans a.right
  assoc {a b c} h k := by
    rw [G.multiply_eq h,G.multiply_eq k,G.multiply_eq (a := a.comp b h) (b := c) k,
      G.multiply_eq (a := a) (b := b.comp c k) h]
    exact Arrow.assoc h k

variable {G} {a b c d e : Arrow G}

theorem word_seq (h : G.paths.Seq a b e) : a.word ++ b.word = e.word :=
  congrArg Arrow.word ((G.multiply_eq h.1).symm.trans h.2)

theorem idle_iff : G.paths.Idle a ↔ a.word = [] := by
  refine ⟨fun h => congrArg Arrow.word h,fun h => Arrow.ext rfl ?_ h⟩
  exact (Walk.empty.mp (h ▸ a.walk : G.Walk a.src [] a.dst)).symm

noncomputable def length (G : Incidence E) : Length G.paths where
  rank a := a.word.length
  zero _ := List.length_eq_zero_iff.trans idle_iff.symm
  add h := by rw [← word_seq h,List.length_append]

theorem rigid (G : Incidence E) : G.length.Rigid := by
  intro a b c d e h k t
  obtain ⟨u,v⟩ := Line.by_length ((word_seq h).trans (word_seq k).symm) t
  have s : a.src = c.src := h.src.symm.trans k.src
  have r := a.walk.dst_eq (show G.Walk a.src a.word c.dst by rw [s,u]; exact c.walk)
  exact ⟨Arrow.ext s r u,Arrow.ext (h.1.symm.trans (r.trans k.1))
    (h.dst.symm.trans k.dst) v⟩

theorem nested (G : Incidence E) : G.length.Nested := by
  intro a b c d e h k t
  obtain ⟨l,u,v⟩ := Line.cut_length ((word_seq h).trans (word_seq k).symm) t
  have s : a.src = c.src := h.src.symm.trans k.src
  obtain ⟨x,p,q⟩ := Walk.split (show G.Walk a.src (a.word ++ l) c.dst by rw [s,← u]; exact c.walk)
  obtain rfl := a.walk.dst_eq p
  let m : Arrow G := ⟨_,_,l,q⟩
  exact ⟨m,⟨rfl,(G.multiply_eq (a := a) (b := m) rfl).trans (Arrow.ext s rfl u.symm)⟩,
    ⟨k.1,(G.multiply_eq (a := m) (b := d) k.1).trans
      (Arrow.ext h.1 (k.dst.symm.trans h.dst) v.symm)⟩⟩

theorem atom_edge (h : G.paths.Atom a) (k : ¬ G.paths.Idle a) :
    ∃ i, a = Arrow.edge G i := by
  have n := mt idle_iff.mpr k
  cases w : a.word with
  | nil => contradiction
  | cons i l =>
    have t := Walk.parts.mp (show G.Walk a.src (i :: l) a.dst from w ▸ a.walk)
    let b : Arrow G := ⟨_,_,l,t.2⟩
    have r : G.paths.Seq (Arrow.edge G i) b a :=
      ⟨rfl,(G.multiply_eq (a := Arrow.edge G i) (b := b) rfl).trans
        (Arrow.ext t.1 rfl w.symm)⟩
    rcases h _ _ r with u|u
    · cases idle_iff.mp u
    exact ⟨i,(r.right u).symm⟩

end WeakUnits.Rewriting.Incidence
