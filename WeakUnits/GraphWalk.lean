module
public import WeakUnits.Walks

@[expose] public section

/-! # Matching the walk description used by the simplicial path nerve -/
namespace WeakUnits.Rewriting.Incidence
variable {E : Type} {G : Incidence E} {n : Nat}

namespace Arrow
variable (p : Arrow G)

theorem split (i : Nat) : ∃ z, G.Walk p.src (p.word.take i) z ∧ G.Walk z (p.word.drop i) p.dst :=
  Walk.split (by rw [List.take_append_drop]; exact p.walk)

noncomputable def vertex (i : Nat) := (p.split i).choose

theorem first (i : Nat) : G.Walk p.src (p.word.take i) (p.vertex i) := (p.split i).choose_spec.1
theorem last (i : Nat) : G.Walk (p.vertex i) (p.word.drop i) p.dst := (p.split i).choose_spec.2

@[simp] theorem vertex_zero : p.vertex 0 = p.src :=
  (p.first 0).dst_eq (by simp)
@[simp] theorem vertex_final : p.vertex p.word.length = p.dst :=
  (p.first _).dst_eq (by rw [List.take_length]; exact p.walk)

theorem edge_src {i : Nat} (h : i < p.word.length) : G.src p.word[i] = p.vertex i :=
  (Walk.parts.mp (show G.Walk (p.vertex i) (p.word[i] :: p.word.drop (i+1)) p.dst by
    rw [← List.drop_eq_getElem_cons h]; exact p.last i)).1

theorem edge_dst {i : Nat} (h : i < p.word.length) : G.dst p.word[i] = p.vertex (i+1) := by
  have t := p.first (i+1)
  rw [List.take_succ_eq_append_getElem h] at t
  exact ((p.first i).append (by rw [← p.edge_src h]; exact Walk.single G _)).dst_eq t

noncomputable def indexed (p : Arrow G) (e : p.word.length = n) : G.graph.Walk n where
  vertex i _ := p.vertex i
  edge i h := p.word[i]'(by omega)
  source i h := p.edge_src _
  target i h := p.edge_dst _

end Arrow

def letters (G : Incidence E) (q : G.graph.Walk n) : List E :=
  List.ofFn fun i : Fin n => q.edge i.val i.isLt

theorem reads (q : G.graph.Walk n) :
    G.Walk (q.vertex 0 (Nat.zero_le _)) (G.letters q) (q.vertex n (Nat.le_refl _)) := by
  induction n with
  | zero =>
    rw [letters,List.ofFn_zero]; exact .nil _
  | succ n ih =>
    let r := q.segment (n := n) 1 (by omega)
    have w := ih r
    have e : G.letters q = q.edge 0 (by omega) :: G.letters r := by
      unfold letters
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact q.edge_congr (by simp; omega)
    rw [e]
    apply Walk.cons _ (q.source _ _)
    have a : G.dst (q.edge 0 (by omega)) = r.vertex 0 (by omega) := q.target _ _
    have b : q.vertex (n+1) (by omega) = r.vertex n (by omega) := q.vertex_congr (by omega)
    rw [a,b]
    exact w

def readWalk (G : Incidence E) (q : G.graph.Walk n) : Arrow G := ⟨_,_,_,reads q⟩

@[simp] theorem size_readWalk (q : G.graph.Walk n) : (G.readWalk q).word.length = n :=
  List.length_ofFn

theorem read_indexed (p : Arrow G) (e : p.word.length = n) : G.readWalk (p.indexed e) = p := by
  subst n
  apply Arrow.ext p.vertex_zero p.vertex_final
  change (List.ofFn fun i : Fin p.word.length => p.word[i]) = p.word
  exact List.ext_getElem (by simp) (by intros; simp)

theorem read_inj {q r : G.graph.Walk n} (e : G.readWalk q = G.readWalk r) : q = r := by
  have h : G.letters q = G.letters r := congrArg Arrow.word e
  have s (i : Nat) (k : i < n) : q.edge i k = r.edge i k := by
    have a : (G.letters q)[i]? = (G.letters r)[i]? := by rw [h]
    simpa [letters,List.getElem?_eq_getElem,k] using a
  apply Pasting.Graph.Walk.ext _ s
  intro i k
  cases i with
  | zero => exact congrArg Arrow.src e
  | succ i =>
    exact (q.target i k).symm.trans ((congrArg G.dst (s i k)).trans (r.target i k))

theorem indexed_read (q : G.graph.Walk n) :
    (G.readWalk q).indexed (size_readWalk q) = q := read_inj (read_indexed _ _)

end WeakUnits.Rewriting.Incidence
