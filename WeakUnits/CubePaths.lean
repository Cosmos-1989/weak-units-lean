module
public import WeakUnits.TopOrder

@[expose] public section

/-!
# Sequential paths through a cube

Each name is executed once, at the vertex determined by its prefix.
An adjacent transposition gives precisely a square of the cube,
including the actions on the unchanged suffix.
-/
namespace WeakUnits.Rewriting.Cube
open Marked
variable {P : Rules} {Z : Three P} {I : Type} [DecidableEq I]
    (C : Cube Z I) {p q : List I} {i j : I} {s : I → Bool}

def set (s : I → Bool) (i : I) (v : Bool) : I → Bool :=
  fun j => if j = i then v else s j

def put (s : I → Bool) (i : I) := set s i true

def done (s : I → Bool) (p : List I) : I → Bool := p.foldl put s

def zero (_ : I) := false
def one (_ : I) := true

@[simp] theorem done_nil (s : I → Bool) : done s [] = s := rfl
@[simp] theorem done_cons (s : I → Bool) (i : I) (p : List I) :
    done s (i::p) = done (put s i) p := rfl

@[simp] theorem done_append (s : I → Bool) (p q : List I) :
    done s (p ++ q) = done (done s p) q := List.foldl_append

theorem done_true (s : I → Bool) (p : List I) (i : I) :
    done s p i = true ↔ i ∈ p ∨ s i = true := by
  induction p generalizing s with
  | nil => simp
  | cons j p ih =>
    rw [done_cons,ih,List.mem_cons]
    by_cases e : i = j
    · simp [put,set,e]
    simp [put,set,e]

theorem done_zero (p : List I) (i : I) : done zero p i = true ↔ i ∈ p := by
  simp [done_true,zero]

theorem done_all (all : ∀ i, i ∈ p) (s : I → Bool) : done s p = one := by
  funext i; exact (done_true _ _ _).mpr (.inl (all _))

theorem edge_set (s : I → Bool) (i : I) (v : Bool) :
    C.edge (set s i v) i = C.edge s i :=
  C.edge_congr i (fun _ n => ite_eq_right n)

theorem edge_target (s : I → Bool) (i : I) :
    (C.edge s i).atSide true = C.vertex (put s i) := by
  have e := C.edge_incident (put s i) i
  rw [put,edge_set,show set s i true i = true from ite_eq_left rfl] at e
  exact e

omit [DecidableEq I] in
theorem edge_source {s : I → Bool} {i : I} (h : s i = false) :
    (C.edge s i).atSide false = C.vertex s := h ▸ C.edge_incident s i

theorem put_comm (s : I → Bool) (i j : I) :
    put (put s i) j = put (put s j) i := by
  funext k
  by_cases u : k = i <;> by_cases v : k = j <;> simp [put,set,u,v] <;> simp_all

theorem swap_edges (ne : i ≠ j) (hi : s i = false) (hj : s j = false) :
    Swap (C.edge s i) (C.edge (put s i) j) (C.edge s j) (C.edge (put s j) i) := by
  let f (a b : Bool) := set (set s i a) j b
  have u (k : I) (h : s k = false) : set s k false = s := by
    funext x
    by_cases e : x = k
    · subst x; exact (ite_eq_left rfl).trans h.symm
    exact ite_eq_right e
  have first : f false false = s := by rw [show f false false = set (set s i false) j false from rfl,
    u i hi,u j hj]
  have second : f true false = put s i := by
    funext k
    by_cases h : k = j
    · subst k; simp [f,put,set,Ne.symm ne,hj]
    exact ite_eq_right h
  have third : f false true = put s j := by unfold f; rw [u i hi]; rfl
  have square := C.rectangle ne f (fun _ _ => by simp [f,set,ne])
    (fun _ _ => by simp [f,set]) (fun _ _ _ a b => by simp [f,set,a,b])
  rw [first,second,third] at square
  exact square

noncomputable def script (s : I → Bool) : List I → Script Z I
  | [] => []
  | i::p => (i,C.edge s i) :: script (put s i) p

@[simp] theorem labels_script (s : I → Bool) (p : List I) : labels (C.script s p) = p := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => exact congrArg (List.cons i) (ih _)

theorem script_append (s : I → Bool) (p q : List I) :
    C.script s (p ++ q) = C.script s p ++ C.script (done s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append,script,done_cons,ih]

theorem runs (nd : p.Nodup) (start : ∀ i ∈ p, s i = false) :
    Run3 (C.vertex s) (plain (C.script s p)) (C.vertex (done s p)) := by
  induction p generalizing s with
  | nil => exact .nil _
  | cons i p ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    have hi := start i List.mem_cons_self
    apply Run3.cons (C.edge_source hi).symm
    rw [edge_target]
    exact ih m fun j e => (ite_eq_right (show j ≠ i from fun u => n (u ▸ e))).trans
      (start j (List.mem_cons_of_mem i e))

theorem adjacent (nd : (p ++ i::j::q).Nodup) :
    Move (C.script zero (p ++ i::j::q)) (C.script zero (p ++ j::i::q)) := by
  obtain ⟨_,t,h⟩ := List.nodup_append.mp nd
  have a : i ≠ j := (List.pairwise_cons.mp t).1 _ List.mem_cons_self
  have u : done zero p i = false := Bool.eq_false_iff.mpr (fun e =>
    h i ((done_zero p i).mp e) i List.mem_cons_self rfl)
  have v : done zero p j = false := Bool.eq_false_iff.mpr (fun e =>
    h j ((done_zero p j).mp e) j (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
  rw [script_append,script_append]
  apply Move.after
  simp only [script]
  rw [put_comm _ i j]
  exact .first _ _ _ (C.swap_edges a u v)

theorem shuffle (nd : p.Nodup) (h : p.Perm q) :
    Reach (C.script zero p) (C.script zero q) := by
  have r := Orders.connected (R := fun _ _ => False)
    (s := p) (t := q) (by exact nd.imp (fun _ => id)) (by exact (h.nodup nd).imp (fun _ => id)) h
  clear h
  induction r with
  | refl => exact .refl _
  | trans a _ ih jh => exact (ih nd).trans (jh (a.perm.nodup nd))
  | swap _ _ _ _ _ _ => exact .step (C.adjacent nd)

end WeakUnits.Rewriting.Cube
