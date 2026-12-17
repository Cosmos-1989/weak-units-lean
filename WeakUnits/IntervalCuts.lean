module
public import WeakUnits.IntervalBlocks

@[expose] public section

/-! # Labels of all initial and final intervals determine the flag -/
namespace WeakUnits.Interval.Chain
open Words Cutting Orders Factorizations
variable {C G : Type} {M : Model G C} {K : Book M} {A : Category C}
  {n : Nat} {a : C} {p q : Chain A n} {F : Flags (K.R a)} (H : Attached K A)

def split (h : p.total = a) (i) (hi : i ≤ n) : K.Pair a :=
  ⟨_,_,H.graph.mpr ⟨(p.cut i hi).1,(p.cut i hi).2.trans h⟩⟩

theorem split_rank (h : p.total = a) (i) (hi : i ≤ n) :
    ((K.D a).base.filter (split H h i hi).mark).length =
    K.top.count (p.part 0 i (Nat.zero_le _) hi) :=
  (split H h i hi).split.rank _ _

theorem split_step (h : p.total = a) (i : Fin n) :
    K.top.count (split H h (i.val+1) i.isLt).left =
      K.top.count (split H h i.val (Nat.le_of_lt i.isLt)).left + K.top.count (p.edge i) :=
  weight _ (H.graph.mpr (p.join 0 _ _ (Nat.zero_le _) (Nat.le_succ i.val) i.isLt))

theorem positive_by_marks (h : p.total = a) (k : q.total = a) (pos : p.Positive)
    (e : ∀ i hi, (split H h i hi).mark = (split H k i hi).mark) : q.Positive := by
  intro i t
  have eq (i hi) := congrArg (fun v => K.top.count (Book.Pair.left (K := K) (a := a) v))
    (Book.Pair.inj (e i hi))
  have r := split_step H h i
  rw [eq,eq,split_step H k i,(H.zero _).mpr t] at r
  exact pos i ((H.zero _).mp (by omega))

theorem boundary_mark {i j hi l s} (h : p.total = a) (u : (K.D a).run s l)
    (b : HasBoundary (M := M) p i hi l j) :
    (split H h i hi).mark = initial s j := by
  obtain ⟨_,_,rfl,w,v,rfl⟩ := b
  exact (split H h i hi).split.unique _ _ ⟨(split H h i hi).seq,_,_,_,u,w,v,rfl⟩

theorem marks (h : p.total = a) (g : Records K.top (K.D a) p.edges F) (v) :
    F.has v ↔ ∃ i, ∃ hi : i < n, 0 < i ∧ (split H h i (Nat.le_of_lt hi)).mark = v := by
  rcases g with ⟨e,_,rfl⟩|⟨_,⟨s,l,L,u,b,rfl⟩,w⟩
  · have t : n = 0 := p.len.symm.trans (congrArg List.length e)
    exact ⟨fun u => False.elim u,fun ⟨i,k,_⟩ => by omega⟩
  cases n with
  | zero => exact False.elim (b.nonempty.2 rfl)
  | succ n =>
    obtain ⟨left,right⟩ := boundaries H p b
    rw [← w.mem,ideals,List.mem_map]
    constructor
    · rintro ⟨j,t,rfl⟩
      obtain ⟨i,hi,r,z⟩ := left _ t
      exact ⟨_,hi,r,boundary_mark H h u z⟩
    rintro ⟨i,hi,r,rfl⟩
    obtain ⟨j,t,z⟩ := right i hi r
    exact ⟨j,t,(boundary_mark H h u z).symm⟩

theorem eq_by_marks (h : p.total = a) (k : q.total = a) (pos : p.Positive)
    (e : ∀ i hi, (split H h i hi).mark = (split H k i hi).mark) : p = q := by
  have z := p.string pos H
  have w := q.string (positive_by_marks H h k pos e) H
  rw [h] at z
  rw [k] at w
  obtain ⟨U,r⟩ := (string_iff K.top (K.D a) _).mp z
  obtain ⟨V,t⟩ := (string_iff K.top (K.D a) _).mp w
  apply eq_edges _ (congrArg A.src (h.trans k.symm))
  apply (Records.equal K.top (K.D a) r t).mpr
  apply Join.Levels.ext
  intro v
  simp only [marks H h r,marks H k t,e]

end WeakUnits.Interval.Chain
