module
public import WeakUnits.PlaneCells

@[expose] public section

/-!
# Strict monoidal categories with object set a free monoid

The product on objects is concatenation. Only the values of vertical
multiplication at matching pairs enter the axioms or the universal property.
-/
namespace WeakUnits.Rewriting

structure Algebra (E : Type) where
  hom : Type
  src : hom → List E
  dst : hom → List E
  id : List E → hom
  seq : hom → hom → hom
  tensor : hom → hom → hom
  src_id : ∀ x, src (id x) = x
  dst_id : ∀ x, dst (id x) = x
  src_seq : ∀ {p q}, dst p = src q → src (seq p q) = src p
  dst_seq : ∀ {p q}, dst p = src q → dst (seq p q) = dst q
  left : ∀ p, seq (id (src p)) p = p
  right : ∀ p, seq p (id (dst p)) = p
  assoc : ∀ {p q r}, dst p = src q → dst q = src r → seq (seq p q) r = seq p (seq q r)
  src_tensor : ∀ p q, src (tensor p q) = src p ++ src q
  dst_tensor : ∀ p q, dst (tensor p q) = dst p ++ dst q
  tensor_id : ∀ x y, tensor (id x) (id y) = id (x ++ y)
  start : ∀ p, tensor (id []) p = p
  stop : ∀ p, tensor p (id []) = p
  horizontal : ∀ p q r, tensor (tensor p q) r = tensor p (tensor q r)
  interchange : ∀ {p q r s}, dst p = src q → dst r = src s →
    tensor (seq p q) (seq r s) = seq (tensor p r) (tensor q s)

namespace Cell
variable {P : Rules} {a b c d : Cell P}

theorem src_seq (h : a.dst = b.src) : (a.seq b).src = a.src := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  rw [seq_mk p q h]
  rfl

theorem dst_seq (h : a.dst = b.src) : (a.seq b).dst = b.dst := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  rw [seq_mk p q h]
  rfl

theorem count_seq (h : a.dst = b.src) : (a.seq b).count = a.count + b.count := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  rw [seq_mk p q h]
  exact List.length_append

theorem left (a : Cell P) : (id a.src).seq a = a := by
  obtain ⟨p,rfl⟩ := rep a
  rw [src_mk,id,seq_mk _ _ rfl]
  rfl

theorem right (a : Cell P) : a.seq (id a.dst) = a := by
  obtain ⟨p,rfl⟩ := rep a
  rw [dst_mk,id,seq_mk _ _ rfl]
  exact eq.mpr ⟨rfl,by simp [Path.seq,Path.id,Exchange.refl]⟩

theorem assoc (h : a.dst = b.src) (k : b.dst = c.src) :
    (a.seq b).seq c = a.seq (b.seq c) := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  obtain ⟨r,rfl⟩ := rep c
  rw [seq_mk p q h,seq_mk q r k,seq_mk (p.seq q h) r k,seq_mk p (q.seq r k) h]
  exact eq.mpr ⟨rfl,by simp [Path.seq,Exchange.refl]⟩

@[simp] theorem src_tensor (a b : Cell P) : (a.tensor b).src = a.src ++ b.src := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  rfl

@[simp] theorem dst_tensor (a b : Cell P) : (a.tensor b).dst = a.dst ++ b.dst := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  rfl

@[simp] theorem count_tensor (a b : Cell P) : (a.tensor b).count = a.count + b.count := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  simp [Path.tensor,frame]

theorem start (a : Cell P) : (id []).tensor a = a := by
  obtain ⟨p,rfl⟩ := rep a
  exact (eq (p := (Path.id []).tensor p) (q := p)).mpr ⟨rfl,by change Exchange (frame [] [] p.steps) p.steps; rw [frame_nil]; exact .refl _⟩

theorem stop (a : Cell P) : a.tensor (id []) = a := by
  obtain ⟨p,rfl⟩ := rep a
  exact (eq (p := p.tensor (Path.id [])) (q := p)).mpr ⟨List.append_nil _,
    by change Exchange (frame [] [] p.steps ++ []) p.steps; rw [frame_nil,List.append_nil]; exact .refl _⟩

theorem horizontal (a b c : Cell P) : (a.tensor b).tensor c = a.tensor (b.tensor c) := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  obtain ⟨r,rfl⟩ := rep c
  simp only [tensor_mk]
  apply eq.mpr
  refine ⟨List.append_assoc _ _ _,?_⟩
  simp only [Path.tensor,frame_append,frame_frame,List.append_nil,List.nil_append,List.append_assoc]
  exact .refl _

theorem interchange (ab : a.dst = b.src) (cd : c.dst = d.src) :
    (a.seq b).tensor (c.seq d) = (a.tensor c).seq (b.tensor d) := by
  obtain ⟨p,rfl⟩ := rep a
  obtain ⟨q,rfl⟩ := rep b
  obtain ⟨r,rfl⟩ := rep c
  obtain ⟨s,rfl⟩ := rep d
  rw [seq_mk p q ab,seq_mk r s cd,tensor_mk,tensor_mk,tensor_mk,
    seq_mk _ _ (Path.append_eq ab cd)]
  exact eq.mpr (Path.interchange _ _ _ _ _ _)

theorem zero_iff (a : Cell P) : count a = 0 ↔ a = id a.src := by
  obtain ⟨p,rfl⟩ := rep a
  constructor
  · intro h
    have e := List.length_eq_zero_iff.mp (show p.steps.length = 0 from h)
    exact (eq (p := p) (q := Path.id p.src)).mpr ⟨rfl,by rw [e]; exact .refl _⟩
  · intro h
    rw [h]
    rfl

end Cell

noncomputable def free (P : Rules) : Algebra P.Edge where
  hom := Cell P
  src := Cell.src
  dst := Cell.dst
  seq := Cell.seq
  id := Cell.id
  tensor := Cell.tensor
  src_id _ := rfl
  dst_id _ := rfl
  src_seq := Cell.src_seq
  dst_seq := Cell.dst_seq
  left := Cell.left
  right := Cell.right
  assoc := Cell.assoc
  src_tensor := Cell.src_tensor
  dst_tensor := Cell.dst_tensor
  tensor_id _ _ := rfl
  start := Cell.start
  stop := Cell.stop
  horizontal := Cell.horizontal
  interchange := Cell.interchange

end WeakUnits.Rewriting
