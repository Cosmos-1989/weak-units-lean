module
public import WeakUnits.DiscreteScripts

@[expose] public section

/-!
# Recovering a simultaneous replacement

All initial actions are read from the orbit. To identify an action at
an arbitrary prefix, cross the last letter of that prefix. The other
two initial edges of this square are known by induction. Uniqueness
of square completion then fixes the action at the longer prefix.
-/
namespace WeakUnits.Rewriting.Marked
open Orders Histories Cube
variable {P : Rules} {Z : Three P} {I : Type} {s t u v : Script Z I}
  {i j : I} {a b : Action Z} {x y : Cell P}

theorem Free.first (h : Free s) (m : i ∈ labels s) :
    ∃ a t, Reach s ((i,a)::t) := by
  obtain ⟨q,k⟩ := bring m
  obtain ⟨_|⟨⟨i',a⟩,t⟩,p,e⟩ := h _ k
  · cases e
  obtain ⟨rfl,_⟩ := List.cons.inj e
  exact ⟨a,t,p⟩

theorem Free.two (h : Free s) (mi : i ∈ labels s) (mj : j ∈ labels s) (n : i ≠ j) :
    ∃ a b t, Reach s ((i,a)::(j,b)::t) := by
  obtain ⟨q,k⟩ := bring mi
  obtain ⟨r,g⟩ := bring ((List.mem_cons.mp (k.mem_iff.mp mj)).resolve_left (Ne.symm n))
  obtain ⟨t,p,e⟩ := h _ (k.trans (.cons i g))
  obtain ⟨w,l,a,b,rfl,f,_⟩ := expose (p := []) e
  have z : w = [] := by simpa [labels] using f
  subst w
  exact ⟨a,b,l,p⟩

theorem first_unique (nd : (labels s).Nodup) (h : Reach s ((i,a)::u)) (g : Reach s ((i,b)::v)) :
    a = b := by
  classical
  have k := prefix_agreement (system nd) (observations nd)
    (x := ⟨_,h⟩) (y := ⟨_,g⟩) (p := [i]) (s := labels u) (t := labels v)
    rfl rfl (i := 0) (by simp)
  exact Option.some.inj k

theorem Free.cross (h : Free s) (nd : (labels s).Nodup)
    (g : Reach s (u ++ (i,a)::(j,b)::v)) :
    ∃ c d, Reach s (u ++ (j,c)::(i,d)::v) ∧ Swap a b c d := by
  classical
  have n := g.perm.nodup nd
  have f : Flip i j (labels (u ++ (i,a)::(j,b)::v)) (labels u ++ j::i::labels v) := by
    rw [labels_append]; exact Flip.after _ _ _ _
  obtain ⟨w,r,e⟩ := h _ (g.perm.trans f.perm)
  obtain ⟨k,z,m⟩ := force (u := u ++ (i,a)::(j,b)::v) n (g.symm.trans r) f (e.symm ▸ f)
  obtain ⟨c,d,rfl,o⟩ := m.at_pair n z
  exact ⟨c,d,g.trans (.step m),o⟩

def Initial (s : Script Z I) (f : I → Action Z) := ∀ i, ∃ t, Reach s ((i,f i)::t)

theorem Free.initial (h : Free s) (all : ∀ i, i ∈ labels s) :
    ∃ f, Initial s f := by
  have e : ∀ i, ∃ a t, Reach s ((i,a)::t) := fun i => h.first (all _)
  exact ⟨fun i => Classical.choose (e i),fun i => Classical.choose_spec (e i)⟩

theorem Initial.pairs {f : I → Action Z} (g : Initial s f) (nd : (labels s).Nodup)
    (h : Free s) (n : i ≠ j) : Compatible (f i) false (f j) false := by
  obtain ⟨u,k⟩ := g i
  obtain ⟨v,t⟩ := g j
  obtain ⟨a,b,r,m⟩ := h.two (k.perm.mem_iff.mpr List.mem_cons_self)
    (t.perm.mem_iff.mpr List.mem_cons_self) n
  obtain ⟨c,d,w,z⟩ := h.cross (u := []) nd m
  rw [first_unique nd k m,first_unique nd t w]
  exact z.start

theorem Initial.incident {f : I → Action Z} (g : Initial s f)
    (r : Run3 x (plain s) y) (i : I) : (f i).atSide false = x := by
  obtain ⟨t,p⟩ := g i
  exact (Run3.cons_iff.mp (p.forget.preserves r)).1.symm

theorem snoc_induction {α : Type} {M : List α → Prop} (l : List α)
    (nil : M []) (snoc : ∀ u a, M u → M (u ++ [a])) : M l := by
  suffices ∀ t : List α, M t.reverse by simpa using this l.reverse
  intro t
  induction t with
  | nil => exact nil
  | cons a u ih => rw [List.reverse_cons]; exact snoc _ a ih

variable [DecidableEq I] {C : Cube Z I}

theorem Initial.next (g : Initial s (C.edge zero)) (nd : (labels s).Nodup)
    (h : Free s) (m : Reach s (u ++ (i,a)::v)) : a = C.edge (done zero (labels u)) i := by
  induction u using snoc_induction generalizing i a v with
  | nil =>
    obtain ⟨_,k⟩ := g i
    exact first_unique nd m k
  | snoc p x ih =>
    rcases x with ⟨j,b⟩
    rw [List.append_assoc,List.singleton_append] at m
    obtain ⟨c,d,w,z⟩ := h.cross nd m
    have ib := ih m
    have ic := ih w
    have n := m.perm.nodup nd
    simp only [labels_append,labels_cons] at n
    obtain ⟨_,t,q⟩ := List.nodup_append.mp n
    have ne : j ≠ i := (List.pairwise_cons.mp t).1 _ List.mem_cons_self
    have a1 : done zero (labels p) j = false := Bool.eq_false_iff.mpr (fun e =>
      q j ((done_zero _ _).mp e) j List.mem_cons_self rfl)
    have a2 : done zero (labels p) i = false := Bool.eq_false_iff.mpr (fun e =>
      q i ((done_zero _ _).mp e) i (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    rw [ib,ic] at z
    rw [labels_append,done_append]
    exact (z.start_unique (C.swap_edges ne a1 a2)).1

theorem Initial.rest (g : Initial s (C.edge zero)) (nd : (labels s).Nodup) (h : Free s)
    (m : Reach s (u ++ v)) : v = C.script (done zero (labels u)) (labels v) := by
  induction v generalizing u with
  | nil => rfl
  | cons x v ih =>
    rcases x with ⟨i,a⟩
    have e := g.next nd h m
    have k := ih (u := u ++ [(i,a)]) (by rw [List.append_assoc]; exact m)
    rw [labels_append,done_append] at k
    rw [labels_cons,script]
    exact List.cons.injEq _ _ _ _ |>.mpr ⟨Prod.ext rfl e,k⟩

theorem Initial.script_eq (g : Initial s (C.edge zero)) (nd : (labels s).Nodup)
    (h : Free s) : s = C.script zero (labels s) :=
  g.rest (u := []) nd h (.refl _)

end WeakUnits.Rewriting.Marked
