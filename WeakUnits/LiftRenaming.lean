module
public import WeakUnits.CubeEvaluation

@[expose] public section

/-!
# Lifting an exchange along a renaming

A renaming may identify distinct generating boxes. Their earlier
identities can be carried through a chosen sequence of exchanges
because the sublists on both sides of a box are unchanged.
-/
namespace WeakUnits.Rewriting.Rename

variable {E : Type} {A B : Signature E} (F : Rename A B)

@[simp] theorem src_step (a : Step A.rules) : (F.step a).src = a.src := by
  simp only [step,Step.src,F.src]

@[simp] theorem dst_step (a : Step A.rules) : (F.step a).dst = a.dst := by
  simp only [step,Step.dst,F.dst]

theorem reflects {l : History A.rules} {x y : List E} (h : Run x (F.word l) y) : Run x l y := by
  induction l generalizing x with
  | nil => exact Run.empty.mpr (Run.empty.mp h)
  | cons a l ih =>
    obtain ⟨e,k⟩ := Run.cons_iff.mp h
    rw [src_step] at e
    rw [dst_step] at k
    exact Run.cons_iff.mpr ⟨e,ih k⟩

def Lifts (l k : History B.rules) : Prop :=
  ∀ u, F.word u = l → ∃ v, Exchange u v ∧ F.word v = k

theorem split {u : History A.rules} {p q : History B.rules} {s t : Step B.rules}
    (h : F.word u = p ++ s :: t :: q) :
    ∃ (l k : History A.rules) (a b : A.Box),
      u = l ++ ⟨s.left,a,s.right⟩ :: ⟨t.left,b,t.right⟩ :: k ∧
      p = F.word l ∧ q = F.word k ∧ s.rule = F.box a ∧ t.rule = F.box b := by
  obtain ⟨l,v,rfl,rfl,g⟩ := List.map_eq_append_iff.mp h
  obtain ⟨⟨x,a,y⟩,t1,rfl,rfl,g1⟩ := List.map_eq_cons_iff.mp g
  obtain ⟨⟨z,b,w⟩,k,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp g1
  exact ⟨l,k,a,b,rfl,rfl,rfl,rfl,rfl⟩

theorem lift_swap (p q : History B.rules) (u v w : List E) (a b : B.Box) :
    F.Lifts (p ++ NW u v w a b :: SE u v w a b :: q)
      (p ++ NE u v w a b :: SW u v w a b :: q) ∧
    F.Lifts (p ++ NE u v w a b :: SW u v w a b :: q)
      (p ++ NW u v w a b :: SE u v w a b :: q) := by
  constructor
  · intro r e
    obtain ⟨l,k,c,d,h,rfl,rfl,rfl,rfl⟩ := F.split e
    simp only [NW,SE,F.src,F.dst] at h
    subst r
    exact ⟨_,Exchange.swap l k u v w c d,by
      simp [word,step,NE,SW,F.src,F.dst]⟩
  intro r e
  obtain ⟨l,k,d,c,h,rfl,rfl,rfl,rfl⟩ := F.split e
  simp only [NE,SW,F.src,F.dst] at h
  subst r
  exact ⟨_,(Exchange.swap l k u v w c d).symm,by
    simp [word,step,NW,SE,F.src,F.dst]⟩

theorem Lifts.trans {F : Rename A B} {l k m : History B.rules}
    (h : F.Lifts l k) (g : F.Lifts k m) : F.Lifts l m := by
  intro u e
  obtain ⟨v,r,a⟩ := h u e
  obtain ⟨w,s,b⟩ := g v a
  exact ⟨w,r.trans s,b⟩

theorem lifts {l k : History B.rules} (e : Exchange l k) : F.Lifts l k ∧ F.Lifts k l := by
  induction e with
  | refl => constructor <;> exact fun u e => ⟨u,.refl _,e⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,jh.2.trans ih.2⟩
  | swap => exact F.lift_swap _ _ _ _ _ _ _

theorem represent {c : Cell A.rules} {p : Path B.rules} (e : F.fill.act c = Cell.ofPath p) :
    ∃ q, c = Cell.ofPath q ∧ F.path q = p := by
  obtain ⟨r,rfl⟩ := c.rep
  rw [Fill.act_mk,fill_path] at e
  have ed := Path.end_eq (Cell.eq.mp e)
  obtain ⟨s,h⟩ := Cell.eq.mp e
  obtain ⟨l,g,b⟩ := (F.lifts h).1 _ rfl
  exact ⟨⟨r.src,r.dst,l,g.preserves.mp r.runs⟩,Cell.eq.mpr ⟨rfl,g⟩,
    Path.ext s ed b⟩

end WeakUnits.Rewriting.Rename
