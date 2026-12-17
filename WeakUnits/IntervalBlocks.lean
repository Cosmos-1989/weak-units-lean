module
public import WeakUnits.TopNerve

@[expose] public section

/-! # Every prefix of the labelled string is a cut of its total history -/
namespace WeakUnits.Interval.Chain
open Words Cutting
variable {C G : Type} {M : Model G C} {K : Book M} {A : Category C}
  {n : Nat} {a : C} {l : List G} {L : List Nat} (H : Attached K A)

include H in
theorem total_of_blocks (p : Chain A (n+1)) (b : Blocks M l L p.edges) :
    M.presents p.total l := by
  induction n generalizing l L with
  | zero =>
    rw [edges_cons,show p.tail.edges = [] from rfl] at b
    cases b with
    | one _ e => exact e
    | more _ _ u => exact False.elim (u.nonempty.2 rfl)
  | succ n ih =>
    rw [edges_cons] at b
    generalize hp : p.tail.edges = w at b
    cases b with
    | one => have := congrArg List.length hp; simp [len] at this
    | more _ t b =>
      subst w
      exact K.top.glue (H.graph.mpr p.front) t (ih _ b)

def HasBoundary (p : Chain A n) (i) (hi : i ≤ n) (l : List G) (j : Nat) : Prop :=
  ∃ u v, l = u ++ v ∧ M.presents (p.part 0 i (Nat.zero_le _) hi) u ∧
    M.presents (p.part i n hi (Nat.le_refl _)) v ∧ u.length = j

include H in
theorem boundaries (p : Chain A (n+1)) (b : Blocks M l L p.edges) :
    (∀ j ∈ L, ∃ i, ∃ hi : i < n+1, 0 < i ∧ HasBoundary (M := M) p i (Nat.le_of_lt hi) l j) ∧
    (∀ i (hi : i < n+1), 0 < i → ∃ j ∈ L, HasBoundary (M := M) p i (Nat.le_of_lt hi) l j) := by
  induction n generalizing l L with
  | zero =>
    rw [edges_cons,show p.tail.edges = [] from rfl] at b
    cases b with
    | one => exact ⟨fun _ t => False.elim (List.not_mem_nil t),fun i hi pos => by omega⟩
    | more _ _ u => exact False.elim (u.nonempty.2 rfl)
  | succ n ih =>
    rw [edges_cons] at b
    generalize hp : p.tail.edges = w at b
    cases b with
    | one => have := congrArg List.length hp; simp [len] at this
    | @more u v L _ _ pos m b =>
      subst w
      have f := total_of_blocks H p.tail b
      have first : HasBoundary (M := M) p 1 (by omega) (u ++ v) u.length := ⟨_,_,rfl,m,f,rfl⟩
      have next {i j} (hi : i < n+1)
          (a : HasBoundary (M := M) p.tail i (Nat.le_of_lt hi) v j) :
          HasBoundary (M := M) p (i+1) (by omega) (u ++ v) (u.length+j) := by
        obtain ⟨w,r,rfl,g,k,rfl⟩ := a
        exact ⟨u ++ w,r,(List.append_assoc _ _ _).symm,
          K.top.glue (H.graph.mpr (p.join 0 1 (i+1) (by omega) (by omega) (by omega))) m g,
          k,List.length_append⟩
      obtain ⟨left,right⟩ := ih p.tail b
      constructor
      · intro j t
        rcases List.mem_cons.mp t with rfl|e
        · exact ⟨1,by omega,by omega,first⟩
        obtain ⟨k,y,rfl⟩ := List.mem_map.mp e
        obtain ⟨i,hi,_,a⟩ := left k y
        exact ⟨i+1,by omega,by omega,next hi a⟩
      intro i hi a
      by_cases e : i = 1
      · subst i
        exact ⟨_,List.mem_cons_self,first⟩
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨j,t,w⟩ := right i (by omega) (by omega)
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,t,rfl⟩),next (by omega) w⟩

end WeakUnits.Interval.Chain
