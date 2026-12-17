module
public import WeakUnits.CubePaths

@[expose] public section

/-!
# Antichains and arbitrary orderings

Discreteness is independent of the initial names and the representing word.
Every reordering of the names is obtained by actual exchanges.
-/
namespace WeakUnits.Rewriting.Marked
open Orders Histories
variable {P : Rules} {Z : Three P} {E F : Type} {s t : Script Z E}

def Free (s : Script Z E) := ∀ w, (labels s).Perm w → ∃ t, Reach s t ∧ labels t = w

theorem Free.reach (h : Free s) (g : Reach s t) : Free t := by
  intro w p
  obtain ⟨r,a,b⟩ := h w (g.perm.trans p)
  exact ⟨r,g.symm.trans a,b⟩

theorem perm_lift (f : E → F) {p : List E} {q : List F} (h : (p.map f).Perm q) :
    ∃ k, p.Perm k ∧ k.map f = q := by
  induction q generalizing p with
  | nil =>
    have l := h.length_eq
    simp at l
    exact ⟨p,.refl _,by rw [l]; rfl⟩
  | cons a q ih =>
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
    have j : (u ++ b::v).Perm (b::(u ++ v)) := List.perm_middle
    obtain ⟨r,g,e⟩ := ih ((j.map f).symm.trans h).cons_inv
    exact ⟨b::r,j.trans (.cons b g),congrArg (List.cons _) e⟩

def repaint (f : E → F) (s : Script Z E) : Script Z F := s.map (Prod.map f id)

@[simp] theorem labels_repaint (f : E → F) (s : Script Z E) :
    labels (repaint f s) = (labels s).map f := by
  simp [labels,repaint,Function.comp_def]

@[simp] theorem plain_repaint (f : E → F) (s : Script Z E) : plain (repaint f s) = plain s := by
  simp [plain,repaint,Function.comp_def]

theorem Move.repaint (f : E → F) (h : Move s t) : Move (repaint f s) (repaint f t) := by
  induction h with
  | first i j l h => exact .first (f i) (f j) _ h
  | later _ _ ih => exact .later _ ih

theorem Reach.repaint (f : E → F) (h : Reach s t) : Reach (repaint f s) (repaint f t) := by
  obtain ⟨_,p⟩ := h
  induction p with
  | done => exact .refl _
  | next g _ _ ih => exact (Reach.step (g.repaint f)).trans ih

theorem Free.repaint (h : Free s) (f : E → F) : Free (repaint f s) := by
  intro w p
  rw [labels_repaint] at p
  obtain ⟨q,u,rfl⟩ := perm_lift f p
  obtain ⟨r,a,b⟩ := h _ u
  exact ⟨_,a.repaint f,by rw [labels_repaint,b]⟩

theorem eq_of_parts (a : labels s = labels t) (b : plain s = plain t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> first | rfl | cases a
  | cons x s ih =>
    cases t with
    | nil => cases a
    | cons y t =>
      obtain ⟨f,l⟩ := List.cons.inj a
      obtain ⟨g,r⟩ := List.cons.inj b
      rw [show x = y from Prod.ext f g,ih l r]

theorem align {p : List E} {q : List F} (n : p.Nodup) (all : ∀ i, i ∈ p)
    (e : p.length = q.length) : ∃ f : E → F, p.map f = q := by
  classical
  let f (i : E) := q[p.idxOf i]'(e ▸ List.idxOf_lt_length_iff.mpr (all i))
  refine ⟨f,List.ext_getElem (by simpa) ?_⟩
  intro i h k
  rw [List.getElem_map]
  simp only [f,n.idxOf_getElem]

theorem repaint_of_plain {r : Script Z F} (n : (labels s).Nodup) (all : ∀ i, i ∈ labels s)
    (e : plain s = plain r) : ∃ f : E → F, repaint f s = r := by
  obtain ⟨f,h⟩ := align (q := labels r) n all (by
    simpa [labels,plain] using congrArg List.length e)
  exact ⟨f,eq_of_parts ((labels_repaint f s).trans h) ((plain_repaint f s).trans e)⟩

theorem Free.of_plain (h : Free s) {r : Script Z F} (n : (labels s).Nodup)
    (all : ∀ i, i ∈ labels s) (e : plain s = plain r) : Free r := by
  obtain ⟨f,rfl⟩ := repaint_of_plain n all e
  exact h.repaint _

def Discrete (l : Steps3 Z) := ∀ i j, ¬ precedes l i j

theorem bring {p : List E} {i : E} (m : i ∈ p) : ∃ q, p.Perm (i::q) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨_,List.perm_middle⟩

theorem all_number (l : Steps3 Z) (i) : i ∈ labels (number l) := by
  rw [labels_number]; exact List.mem_finRange _

theorem discrete_iff (l : Steps3 Z) : Discrete l ↔ Free (number l) := by
  constructor
  · intro h w p
    have g : Orders.Extends (precedes l) w := (p.nodup (nd_number _)).imp fun _ => h _ _
    obtain ⟨⟨t,r⟩,e,_⟩ := (linear_extension_iff (system (nd_number l)) (start _) w).mp ⟨p,g⟩
    exact ⟨t,r,e⟩
  intro h i j r
  obtain ⟨q,u⟩ := bring (all_number l j)
  obtain ⟨t,k,e⟩ := h _ u
  have a := r ⟨t,k⟩
  change (labels t).idxOf i < (labels t).idxOf j at a
  rw [e,List.idxOf_cons_self] at a
  exact Nat.not_lt_zero _ a

theorem Discrete.exchange {l k : Steps3 Z} (h : Discrete l) (u : Exchange3 l k) :
    Discrete k := by
  obtain ⟨r,a,b⟩ := lift_exchange u (plain_number _)
  exact (discrete_iff k).mpr (((discrete_iff l).mp h).reach a |>.of_plain
    (a.perm.nodup (nd_number _)) (fun i => a.perm.mem_iff.mp (all_number l i))
    (b.trans (plain_number _).symm))

end WeakUnits.Rewriting.Marked
