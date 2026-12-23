module
public import WeakUnits.Ordinary

@[expose] public section

/-! # Normalizing actions in a strict semimonoidal category -/
namespace WeakUnits.Ordinary
universe u v
noncomputable section

/-- Associativity is strict. No tensor unit is assumed. -/
structure Tensor (C : Category.{u,v}) where
  obj : C.Obj → C.Obj → C.Obj
  map : ∀ {a b c d}, C.Hom a b → C.Hom c d → C.Hom (obj a c) (obj b d)
  one : ∀ a b, map (C.one a) (C.one b) = C.one (obj a b)
  mul : ∀ {a b c d e f} (r : C.Hom a b) (s : C.Hom b c) (t : C.Hom d e) (v : C.Hom e f),
    map (C.mul r s) (C.mul t v) = C.mul (map r t) (map s v)
  assoc : ∀ a b c, obj (obj a b) c = obj a (obj b c)
  assoc_map : ∀ {a b c d e f} (p : C.Hom a b) (q : C.Hom c d) (r : C.Hom e f),
    HEq (map (map p q) r) (map p (map q r))

namespace Tensor
variable {C : Category.{u,v}} (T : Tensor C)
  {a b c d e f g : C.Obj}

theorem heq_mul {a' b' c' : C.Obj} {p : C.Hom a b} {q : C.Hom b c}
    {r : C.Hom a' b'} {s : C.Hom b' c'} (x : a = a') (y : b = b') (z : c = c')
    (h : HEq p r) (k : HEq q s) : HEq (C.mul p q) (C.mul r s) := by
  cases x
  cases y
  cases z
  cases h
  cases k
  rfl

theorem heq_map {a' b' c' d' : C.Obj} {p : C.Hom a b} {q : C.Hom c d}
    {r : C.Hom a' b'} {s : C.Hom c' d'} (x : a = a') (y : b = b') (z : c = c')
    (w : d = d') (h : HEq p r) (k : HEq q s) : HEq (T.map p q) (T.map r s) := by
  cases x
  cases y
  cases z
  cases w
  cases h
  cases k
  rfl

def left (a : C.Obj) : Fun C C where
  obj b := T.obj a b
  map p := T.map (C.one a) p
  one b := T.one a b
  mul p q := by rw [← T.mul,C.left]

def right (a : C.Obj) : Fun C C where
  obj b := T.obj b a
  map p := T.map p (C.one a)
  one b := T.one b a
  mul p q := by rw [← T.mul,C.left]

theorem slide (p : C.Hom a b) (q : C.Hom c d) :
    C.mul (T.map p (C.one c)) (T.map (C.one b) q) =
      C.mul (T.map (C.one a) q) (T.map p (C.one d)) := by
  rw [← T.mul,← T.mul,C.right,C.left,C.left,C.right]

def castIso (h : a = b) (s : Iso C b c) : Iso C a c := h.symm ▸ s

theorem castIso_to (h : a = b) (s : Iso C b c) : HEq (castIso h s).to s.to := by
  cases h
  rfl

theorem iso_ext {p : Iso C a c} {q : Iso C b c} (e : a = b) (h : HEq p.to q.to) : HEq p q := by
  cases e
  cases p with | mk f g u v =>
  cases q with | mk l k s t =>
  change HEq f l at h
  cases h
  have r : g = k := by
    rw [← C.right g,← s,← C.assoc,v,C.left]
  cases r
  rfl

end Tensor
end
end WeakUnits.Ordinary
