module
public import WeakUnits.ThreeFactors
public import WeakUnits.PlaneFactors

@[expose] public section

/-! # Concatenation of three-arrows and positive factorizations -/
namespace WeakUnits.Rewriting.Cell3
variable {P : Rules} {Z : Three P} {a b c : Cell3 Z}

noncomputable def seq : Cell3 Z → Cell3 Z → Cell3 Z := by
  classical
  refine Quotient.lift₂
    (fun p q : Path3 Z => if e : p.dst = q.src then ofPath (p.seq q e) else ofPath p) ?_
  intro p q p' q' h k
  have e : p.dst = p'.dst := Path3.end_eq h
  have f : q.src = q'.src := k.1
  split <;> split
  · exact eq.mpr ⟨h.1,h.2.append k.2⟩
  · exact False.elim (by apply ‹p'.dst ≠ q'.src›; rw [← e,← f]; assumption)
  · exact False.elim (by apply ‹p.dst ≠ q.src›; rw [e,f]; assumption)
  · exact eq.mpr h

theorem seq_mk (p q : Path3 Z) (e : p.dst = q.src) :
    seq (ofPath p) (ofPath q) = ofPath (p.seq q e) := by
  classical
  unfold seq ofPath
  exact dite_eq_left e

@[simp] theorem src_mk (p : Path3 Z) : src (ofPath p) = p.src := rfl
@[simp] theorem dst_mk (p : Path3 Z) : dst (ofPath p) = p.dst := rfl
@[simp] theorem count_mk (p : Path3 Z) : count (ofPath p) = p.steps.length := rfl

theorem src_seq (h : a.dst = b.src) : (a.seq b).src = a.src := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  rw [seq_mk p q h]
  rfl

theorem dst_seq (h : a.dst = b.src) : (a.seq b).dst = b.dst := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  rw [seq_mk p q h]
  rfl

theorem count_seq (h : a.dst = b.src) : (a.seq b).count = a.count + b.count := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  rw [seq_mk p q h]
  exact List.length_append

theorem left (a : Cell3 Z) : (id a.src).seq a = a := by
  obtain ⟨p,rfl⟩ := rep a
  rw [src_mk,id,seq_mk _ _ rfl]
  rfl

theorem right (a : Cell3 Z) : a.seq (id a.dst) = a := by
  obtain ⟨p,rfl⟩ := rep a
  rw [dst_mk,id,seq_mk _ _ rfl]
  exact eq.mpr ⟨rfl,by simp [Path3.seq,Path3.id,Exchange3.refl]⟩

theorem assoc (h : a.dst = b.src) (k : b.dst = c.src) :
    (a.seq b).seq c = a.seq (b.seq c) := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  obtain ⟨r,rfl⟩ := rep c
  rw [seq_mk p q h,seq_mk q r k,seq_mk (p.seq q h) r k,seq_mk p (q.seq r k) h]
  exact eq.mpr ⟨rfl,by simp [Path3.seq,Exchange3.refl]⟩

end WeakUnits.Rewriting.Cell3

namespace WeakUnits.Words
variable {G C : Type} {M : Model G C}

/-- The top product includes the matching condition. -/
structure Top (M : Model G C) where
  seq : C → C → C → Prop
  count : C → Nat
  rep : ∀ a, ∃ l, M.presents a l
  length : ∀ {a l}, M.presents a l → count a = l.length
  glue : ∀ {a b c l k}, seq a b c → M.presents a l → M.presents b k → M.presents c (l ++ k)
  split : ∀ {c l k}, M.presents c (l ++ k) →
    ∃ a b, M.presents a l ∧ M.presents b k ∧ seq a b c

inductive Product (T : Top M) : List C → C → Prop
  | one {a} : 0 < T.count a → Product T [a] a
  | more {a b c p} : 0 < T.count a → Product T p b → T.seq a b c → Product T (a::p) c

theorem Top.product_iff (T : Top M) {p : List C} {a : C} :
    Product T p a ↔ Factors M a p := by
  constructor
  · intro h
    induction h with
    | @one a pos =>
      obtain ⟨l,m⟩ := T.rep a
      rw [T.length m] at pos
      exact ⟨_,_,m,.one (List.length_pos_iff.mp pos) m⟩
    | @more a b c p pos _ g ih =>
      obtain ⟨l,m⟩ := T.rep a
      obtain ⟨k,K,t,u⟩ := ih
      rw [T.length m] at pos
      exact ⟨_,_,T.glue g m t,.more (List.length_pos_iff.mp pos) m u⟩
  rintro ⟨l,K,h,u⟩
  induction u generalizing a with
  | one p g =>
    obtain rfl := M.unique p h g
    exact .one (by rw [T.length h]; exact List.length_pos_iff.mpr p)
  | more p f _ ih =>
    obtain ⟨_,_,u,v,e⟩ := T.split h
    obtain rfl := M.unique p f u
    exact .more (by rw [T.length f]; exact List.length_pos_iff.mpr p) (ih v) e

end WeakUnits.Words

namespace WeakUnits.Rewriting
open Words
variable {P : Rules}

noncomputable def top3 (Z : Three P) : Top (model3 Z) where
  seq a b c := a.dst = b.src ∧ a.seq b = c
  count := Cell3.count
  rep a := by obtain ⟨p,rfl⟩ := a.rep; exact ⟨_,p,rfl,rfl⟩
  length := by rintro _ _ ⟨_,rfl,rfl⟩; rfl
  glue := by
    rintro _ _ _ _ _ ⟨h,rfl⟩ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨_,Cell3.seq_mk p q h,rfl⟩
  split := by
    rintro _ l k ⟨⟨x,y,t,h⟩,rfl,e⟩
    change t = l ++ k at e
    subst t
    obtain ⟨z,f,g⟩ := h.split
    exact ⟨_,_,⟨⟨x,z,l,f⟩,rfl,rfl⟩,⟨⟨z,y,k,g⟩,rfl,rfl⟩,rfl,Cell3.seq_mk _ _ rfl⟩

noncomputable def top2 (P : Rules) : Top (model2 P) where
  seq a b c := a.dst = b.src ∧ a.seq b = c
  count := Cell.count
  rep a := by obtain ⟨p,rfl⟩ := a.rep; exact ⟨_,p,rfl,rfl⟩
  length := by rintro _ _ ⟨_,rfl,rfl⟩; rfl
  glue := by
    rintro _ _ _ _ _ ⟨h,rfl⟩ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨_,Cell.seq_mk p q h,rfl⟩
  split := by
    rintro _ l k ⟨⟨x,y,t,h⟩,rfl,e⟩
    change t = l ++ k at e
    subst t
    obtain ⟨z,f,g⟩ := h.split
    exact ⟨_,_,⟨⟨x,z,l,f⟩,rfl,rfl⟩,⟨⟨z,y,k,g⟩,rfl,rfl⟩,rfl,Cell.seq_mk _ _ rfl⟩

end WeakUnits.Rewriting
