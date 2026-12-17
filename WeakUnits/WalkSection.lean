module
public import WeakUnits.DisplayAlgebra

@[expose] public section

/-! # Maps over the base algebra and operations on legal words -/
namespace WeakUnits.Rewriting.Display
variable {E : Type} {G : Incidence E} {A : Algebra E} (D : Display G A)

structure Section where
  get : ∀ a x y, G.Walk x (A.src a) y → D.Val
  ok : ∀ {a x y} (w : G.Walk x (A.src a) y), D.valid x y a (get a x y w)

variable {D}
namespace Section
variable (L : D.Section)

def family (a : A.hom) : D.Family := ⟨a,L.get a,L.ok⟩

structure Laws : Prop where
  unit : ∀ {x y l} (u : G.Walk x l y),
    L.get (A.id l) x y ((A.src_id l).symm ▸ u) = D.id x l
  seq : ∀ {a b x y} (_ : A.dst a = A.src b) (u : G.Walk x (A.src a) y)
    (v : G.Walk x (A.src b) y) (w : G.Walk x (A.src (A.seq a b)) y),
    L.get (A.seq a b) x y w = D.seq (L.get a x y u) (L.get b x y v)
  tensor : ∀ {a b x y z} (u : G.Walk x (A.src a) y)
    (v : G.Walk y (A.src b) z) (w : G.Walk x (A.src (A.tensor a b)) z),
    L.get (A.tensor a b) x z w = D.tensor (L.get a x y u) (L.get b y z v)

theorem ext {K : D.Section} (h : ∀ a, L.family a = K.family a) : L = K := by
  rcases L with ⟨f,i⟩
  rcases K with ⟨g,j⟩
  have e : f = g := by
    funext a
    have k : (⟨a,f a,i⟩ : D.Family) = ⟨a,g a,j⟩ := h a
    exact eq_of_heq (Family.mk.inj k).2
  subst g; rfl

variable {L}

noncomputable def Laws.hom (h : L.Laws) : Algebra.Hom A D.algebra where
  app := L.family
  src _ := rfl
  dst _ := rfl
  unit := by
    intro x
    refine Family.ext rfl ?_
    intro i j a b
    exact h.unit (show G.Walk i x j from (A.src_id x) ▸ (show G.Walk i (A.src (A.id x)) j from a))
  seq := by
    intro a b e
    apply Family.ext (Family.base_seq (a := L.family a) (b := L.family b) e).symm
    intro x y w v
    have u : G.Walk x (A.src a) y := (A.src_seq e) ▸ w
    have t := Family.advance (a := L.family a) (b := L.family b) e u
    exact (h.seq e u t w).trans (Family.seq_get (a := L.family a) (b := L.family b) e v u t).symm
  tensor := by
    intro a b
    refine Family.ext rfl ?_
    intro x y w v
    obtain ⟨i,u,t⟩ := Family.middle (L.family a) (L.family b) v
    exact (h.tensor u t w).trans (Family.tensor_get (a := L.family a) (b := L.family b) v u t).symm

end Section

namespace Family

theorem get_eq {a b : D.Family} (h : a = b) {x y} (u : G.Walk x (A.src a.base) y)
    (v : G.Walk x (A.src b.base) y) : a.get x y u = b.get x y v := by
  subst b; rfl

end Family

namespace Section

def fromMap (f : Algebra.Hom A D.algebra) (p : ∀ a, (f.app a : D.Family).base = a) :
    D.Section where
  get a x y w := (f.app a : D.Family).get x y (by rw [p]; exact w)
  ok := by
    intro a x y w
    have k : G.Walk x (A.src (f.app a : D.Family).base) y := by rw [p]; exact w
    exact Eq.mp (congrArg (fun b => D.valid x y b ((f.app a : D.Family).get x y k)) (p a))
      ((f.app a : D.Family).ok k)

variable (f : Algebra.Hom A D.algebra) (p : ∀ a, (f.app a : D.Family).base = a)

theorem family_from (a : A.hom) : (fromMap f p).family a = f.app a :=
  Family.ext (p a).symm (fun _ _ _ _ => rfl)

theorem laws_from : (fromMap f p).Laws where
  unit := by
    intro x y l u
    have h := f.unit l
    rw [← family_from f p] at h
    exact Family.get_eq h (Family.identity D u) (Family.identity D u)
  seq := by
    intro a b x y e u v w
    have h := f.seq a b e
    rw [← family_from f p,← family_from f p,← family_from f p] at h
    have t := Family.joined (a := (fromMap f p).family a) (b := (fromMap f p).family b) e u
    exact (Family.get_eq h w t).trans (Family.seq_get e t u v)
  tensor := by
    intro a b x y z u v w
    have h := f.tensor a b
    rw [← family_from f p,← family_from f p,← family_from f p] at h
    have t := Family.both ((fromMap f p).family a) ((fromMap f p).family b) u v
    exact (Family.get_eq h w t).trans (Family.tensor_get t u v)

end Section
end WeakUnits.Rewriting.Display
