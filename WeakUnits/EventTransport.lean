module
public import WeakUnits.EndpointPairs
public import WeakUnits.EventFrame
public import WeakUnits.FlattenNames

@[expose] public section

/-! # Canonical occurrence names under change of drawing or representative -/
namespace WeakUnits.Cutting
open Words Orders Factorizations Rewriting
variable {G C E I J : Type} {M : Model G C} {a x y : C}
  {D : Events M a E} {F : Events M a I} {H : Events M a J}
  {s t : List E} {l k : List G} {f : E → I}

def Relabels (D : Events M a E) (F : Events M a I) (f : E → I) :=
  ∀ {s l}, D.run s l → F.run (s.map f) l

theorem align_swap (r : D.run s l) (h : F.run (s.map f) l) {K : List Nat}
    (m : Locked M.rule K l k) : ∃ v, D.run v k ∧ F.run (v.map f) k := by
  induction m generalizing s with
  | refl => exact ⟨_,r,h⟩
  | trans _ _ ih jh =>
    obtain ⟨_,u,v⟩ := ih r h
    exact jh u v
  | one e _ =>
    obtain ⟨p,q,i,j,rfl,rfl,g⟩ := D.lift r e
    obtain ⟨u,v,b,c,z,w,t⟩ := F.lift h e
    rw [List.map_append,List.map_cons,List.map_cons] at z
    obtain ⟨rfl,a⟩ := List.append_inj z (by simp only [List.length_map]; omega)
    obtain ⟨rfl,t'⟩ := List.cons.inj a
    obtain ⟨rfl,rfl⟩ := List.cons.inj t'
    exact ⟨_,g,by simpa only [List.map_append,List.map_cons] using t⟩

theorem relabels_of_run (r : D.run s l) (h : F.run (s.map f) l) : Relabels D F f := by
  intro t k u
  obtain ⟨_,m,v⟩ := align_swap r h (M.same (D.valid.mpr ⟨_,r⟩) (D.valid.mpr ⟨_,u⟩))
  exact D.named m u ▸ v

theorem change_names (D : Events M a E) (F : Events M a I) :
    ∃ f, Relabels D F f := by
  obtain ⟨_,r⟩ := D.schedule (.refl _) D.start
  obtain ⟨_,h⟩ := F.valid.mp (D.valid.mpr ⟨_,r⟩)
  obtain ⟨f,m⟩ := Marked.align D.nodup D.all ((D.size r).trans (F.size h).symm)
  exact ⟨f,relabels_of_run r (by rwa [m])⟩

theorem Relabels.unique {g : E → I} (r : Relabels D F f) (h : Relabels D F g) : f = g := by
  obtain ⟨_,u⟩ := D.schedule (.refl _) D.start
  exact funext fun i => List.map_inj_left.mp (F.named (r u) (h u)) i (D.all i)

theorem Relabels.refl (D : Events M a E) : Relabels D D id := by
  intro s l h; rwa [List.map_id]

theorem Relabels.comp {g : I → J} (r : Relabels D F f) (h : Relabels F H g) :
    Relabels D H (g ∘ f) := by
  intro s l u; rw [← List.map_map]; exact h (r u)

theorem Relabels.inverse (r : Relabels D F f) :
    ∃ g, Relabels F D g ∧ (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j := by
  obtain ⟨g,t⟩ := change_names F D
  exact ⟨g,t,congrFun (Relabels.unique (r.comp t) (Relabels.refl D)),congrFun (Relabels.unique (t.comp r) (Relabels.refl F))⟩

theorem Relabels.inj (r : Relabels D F f) : Function.Injective f := by
  obtain ⟨_,_,t,_⟩ := r.inverse
  exact injection_of_inverse t

theorem Relabels.ideal (r : Relabels D F f) {p} (h : Ideal F.rel p) :
    Ideal D.rel (p ∘ f) := by
  obtain ⟨_,b,c,t⟩ := realize_chain F.rel F.base F.start [p] (by simpa) (by simp)
  obtain ⟨_,v⟩ := F.schedule b c
  obtain ⟨s,u⟩ := D.valid.mp (F.valid.mpr ⟨_,v⟩)
  have k := t p List.mem_cons_self
  rw [← F.named (r u) v] at k
  exact cut_ideal (D.full u) (D.orders u).2 (List.pairwise_map.mp k)

theorem Relabels.mono (r : Relabels D F f) {i j} (h : D.rel i j) : F.rel (f i) (f j) := by
  classical
  let p := fun k => decide (F.rel k (f j) ∨ k = f j)
  have t : Ideal F.rel p := by
    intro k l e u
    apply decide_eq_true
    rcases of_decide_eq_true u with s|rfl
    · exact .inl (F.trans _ _ _ e s)
    exact .inl e
  have g : F.rel (f i) (f j) ∨ f i = f j :=
    of_decide_eq_true (r.ideal t i j h (decide_eq_true (.inr rfl)))
  exact g.resolve_right (fun e => D.irr j (r.inj e ▸ h))

def Relabels.frame (r : Relabels D F f) : Frame D.rel F.rel (fun _ => True) where
  name := f
  inj := r.inj
  range j := by
    obtain ⟨g,_,_,t⟩ := r.inverse
    exact ⟨fun _ => ⟨g j,t j⟩,fun _ => trivial⟩
  order i j := by
    obtain ⟨g,t,u,_⟩ := r.inverse
    exact ⟨fun e => by simpa only [u] using t.mono e,r.mono⟩

theorem Relabels.split [DecidableEq E] [DecidableEq I] (T : Top M) (r : Relabels D F f)
    {p q} (h : Split T D x y p) (k : Split T F x y q) : q ∘ f = p := by
  obtain ⟨e,s,l,w,u,t,b,rfl⟩ := h
  have v : Split T F x y (initial (s.map f) l.length) := ⟨e,_,_,_,r u,t,b,rfl⟩
  rw [k.unique T F v]
  funext i
  have n := List.idxOf_lt_length_iff.mpr (D.full u i)
  have m : s.idxOf i < (s.map f).length := by simpa
  have z := (F.distinct (r u)).idxOf_getElem _ m
  rw [List.getElem_map,List.getElem_idxOf] at z
  simp only [Function.comp_apply,initial,z]

end WeakUnits.Cutting
