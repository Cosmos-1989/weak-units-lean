module
public import WeakUnits.FactorFlags

@[expose] public section

/-! # A single cut remembers the ordered pair, including the empty ends -/
namespace WeakUnits.Cutting
open Words Orders Factorizations
variable {G C E : Type} {M : Model G C} {T : Top M} {a x y u v : C}

structure Ends (T : Top M) : Prop where
  left : ∀ {x y a}, T.seq x y a → T.count x = 0 → y = a
  right : ∀ {x y a}, T.seq x y a → T.count y = 0 → x = a
  start : ∀ {x y a u v}, T.seq x y a → T.seq u v a →
    T.count x = 0 → T.count u = 0 → x = u
  finish : ∀ {x y a u v}, T.seq x y a → T.seq u v a →
    T.count y = 0 → T.count v = 0 → y = v

theorem weight (T : Top M) (h : T.seq x y a) : T.count a = T.count x + T.count y := by
  obtain ⟨_,l⟩ := T.rep x
  obtain ⟨_,k⟩ := T.rep y
  rw [T.length (T.glue h l k),List.length_append,T.length l,T.length k]

variable (T : Top M) (D : Events M a E) [DecidableEq E] {p q : E → Bool}

def Split (x y : C) (p : E → Bool) : Prop :=
  T.seq x y a ∧ ∃ s l k, D.run s (l ++ k) ∧ M.presents x l ∧ M.presents y k ∧
    initial s l.length = p

theorem splitting (h : T.seq x y a) : ∃ p, Split T D x y p := by
  obtain ⟨l,t⟩ := T.rep x
  obtain ⟨k,u⟩ := T.rep y
  obtain ⟨_,g⟩ := D.valid.mp (T.glue h t u)
  exact ⟨_,h,_,_,_,g,t,u,rfl⟩

theorem Split.unique (h : Split T D x y p) (k : Split T D x y q) : p = q := by
  obtain ⟨_,s,l,m,r,b,c,rfl⟩ := h
  obtain ⟨_,t,l',m',u,b',c',rfl⟩ := k
  have len := (T.length b).symm.trans (T.length b')
  have e : Locked M.rule [l.length] (l ++ m) (l' ++ m') := by
    refine ((M.same b b').left m []).trans ?_
    rw [len]
    exact (M.same c c').right _
  rw [← len]
  exact (List.cons.inj ((D.locked r u).mp e)).1

theorem Split.ideal (h : Split T D x y p) : Ideal D.rel p := by
  obtain ⟨_,_,_,_,r,_,_,rfl⟩ := h
  exact cut_ideal (D.full r) (D.orders r).2 (initial_cut (D.distinct r) _)

theorem Split.rank (h : Split T D x y p) : (D.base.filter p).length = T.count x := by
  obtain ⟨_,s,l,k,r,t,_,rfl⟩ := h
  have b : l.length ≤ s.length := by rw [D.size r,List.length_append]; omega
  rw [((D.orders r).1.filter _).length_eq,count_initial (D.distinct r) b,T.length t]

theorem Split.of_ideal (hp : Ideal D.rel p) : ∃ x y, Split T D x y p := by
  obtain ⟨s,h,k,w⟩ := realize_chain D.rel D.base D.start [p] (by simpa) (by simp)
  obtain ⟨l,t⟩ := D.schedule h k
  let m := (s.filter p).length
  let f := l.take m
  let g := l.drop m
  have b : m ≤ l.length := (D.size t) ▸ List.length_filter_le _ _
  have len : f.length = m := by simp [f,Nat.min_eq_left b]
  have r : D.run s (f ++ g) := by simpa [f,g]
  obtain ⟨_,_,a,c,e⟩ := T.split (D.valid.mpr ⟨_,r⟩)
  exact ⟨_,_,e,_,_,_,r,a,c,by rw [len]; exact initial_count (D.full t) (w _ List.mem_cons_self)⟩

theorem Split.pair (h : Split T D x y p) (s : 0 < T.count x) (t : 0 < T.count y) :
    D.Matches [x,y] [p] := by
  obtain ⟨_,_,_,_,r,b,c,rfl⟩ := h
  rw [T.length b] at s
  rw [T.length c] at t
  exact ⟨_,_,_,r,.more (List.length_pos_iff.mp s) b (.one (List.length_pos_iff.mp t) c),rfl⟩

theorem Split.recover (e : Ends T) (h : Split T D x y p) (k : Split T D u v p) :
    x = u ∧ y = v := by
  have a := weight T h.1
  have b := weight T k.1
  have c := (h.rank T D).symm.trans (k.rank T D)
  by_cases s : T.count x = 0
  · exact ⟨e.start h.1 k.1 s (by omega),(e.left h.1 s).trans (e.left k.1 (by omega)).symm⟩
  by_cases t : T.count y = 0
  · exact ⟨(e.right h.1 t).trans (e.right k.1 (by omega)).symm,e.finish h.1 k.1 t (by omega)⟩
  have u := (D.equal (h.pair T D (by omega) (by omega)) (k.pair T D (by omega) (by omega))).mpr rfl
  simpa using u

end WeakUnits.Cutting
