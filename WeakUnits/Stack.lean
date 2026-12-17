module
public import WeakUnits.OrdinalNerve

@[expose] public section

/-! # A second composition on the simplices of a nerve

The lower operation acts pointwise, including at the vertices and on
repeated intervals. This keeps all faces and degeneracies in the model.
-/
namespace WeakUnits.Interval
open Theta
variable {C : Type} {A B : Category C} {m n : Nat}

structure Stack (A B : Category C) : Prop where
  left : ∀ {x y z}, A.Seq x y z → B.src z = B.src x ∧ B.dst z = B.dst x
  right : ∀ {x y z}, A.Seq x y z → B.src z = B.src y ∧ B.dst z = B.dst y
  point : ∀ o, A.Idle (B.unit o)
  diag : ∀ {a b}, A.Idle a → A.Idle b → B.dst a = B.src b → A.Idle (B.mul a b)
  join : ∀ {x y z a b c}, A.Seq x y z → A.Seq a b c → B.dst x = B.src a →
    A.Seq (B.mul x a) (B.mul y b) (B.mul z c)

namespace Stack
variable (T : Stack A B) {p q : Chain A n}

include T in
theorem span (p : Chain A n) (i j a b) :
    B.src p.total = B.src (p.part i j a b) ∧ B.dst p.total = B.dst (p.part i j a b) := by
  have l := T.right (p.cut i (Nat.le_trans a b))
  have r := T.left (p.join i j n a b (Nat.le_refl _))
  exact ⟨l.1.trans r.1,l.2.trans r.2⟩

def fits (B : Category C) (p q : Chain A n) := B.dst p.total = B.src q.total

include T in
theorem pair (h : fits B p q) (i j a b) :
    B.dst (p.part i j a b) = B.src (q.part i j a b) :=
  (T.span p i j a b).2.symm.trans (h.trans (T.span q i j a b).1)

def product (h : fits B p q) : Chain A n where
  part i j a b := B.mul (p.part i j a b) (q.part i j a b)
  idle i u := T.diag (p.idle i u) (q.idle i u) (T.pair h _ _ _ _)
  join i j k a b c := T.join (p.join i j k a b c) (q.join i j k a b c) (T.pair h _ _ _ _)

noncomputable def mul (p q : Chain A n) : Chain A n := by
  classical
  exact if h : fits B p q then T.product h else p

theorem part (h : fits B p q) (i j a b) :
    (T.mul p q).part i j a b = B.mul (p.part i j a b) (q.part i j a b) := by
  rw [mul,dite_eq_left h]; rfl

theorem total (h : fits B p q) :
    (T.mul p q).total = B.mul p.total q.total := T.part h _ _ _ _

def unit (o : B.Obj) (n : Nat) : Chain A n where
  part _ _ _ _ := B.unit o
  idle _ _ := T.point _
  join _ _ _ _ _ _ := by
    have e := T.point o
    exact ⟨e.equal, (congrArg (fun a => A.mul a (B.unit o)) e).trans (A.left _)⟩

theorem left_unit (p : Chain A n) : T.mul (T.unit (B.src p.total) n) p = p := by
  have h : fits B (T.unit (B.src p.total) n) p := B.dst_unit _
  apply Chain.ext
  intro i j a b
  rw [T.part h]
  change B.mul (B.unit (B.src p.total)) _ = _
  rw [(T.span p _ _ a b).1,B.left]

theorem right_unit (p : Chain A n) : T.mul p (T.unit (B.dst p.total) n) = p := by
  have h : fits B p (T.unit (B.dst p.total) n) := (B.src_unit _).symm
  apply Chain.ext
  intro i j a b
  rw [T.part h]
  change B.mul _ (B.unit (B.dst p.total)) = _
  rw [(T.span p _ _ a b).2,B.right]

theorem assoc {r : Chain A n} (h : fits B p q) (k : fits B q r) :
    T.mul (T.mul p q) r = T.mul p (T.mul q r) := by
  have l : fits B (T.mul p q) r := (congrArg B.dst (T.total h)).trans ((B.target h).trans k)
  have u : fits B p (T.mul q r) := h.trans ((B.source k).symm.trans
    (congrArg B.src (T.total k).symm))
  apply Chain.ext
  intro i j a b
  rw [T.part l,T.part h,T.part u,T.part k,B.assoc (T.pair h _ _ _ _) (T.pair k _ _ _ _)]

noncomputable def enriched : Enriched (theta 1) where
  connected := (Collapse.thetaClosed 1).connected
  Obj := B.Obj
  hom := ordinary A
  src p := B.src p.total
  dst p := B.dst p.total
  unit o := T.unit o _
  mul := T.mul
  src_unit o := B.src_unit o
  dst_unit o := B.dst_unit o
  source h := (congrArg B.src (T.total h)).trans (B.source h)
  target h := (congrArg B.dst (T.total h)).trans (B.target h)
  left := T.left_unit
  right := T.right_unit
  assoc := T.assoc
  domain f p := (T.span p _ _ ((Hom.outer f).mono 0 _ (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _))
    ((Hom.outer f).bound _ (Nat.le_refl _))).1.symm
  codomain f p := (T.span p _ _ ((Hom.outer f).mono 0 _ (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _))
    ((Hom.outer f).bound _ (Nat.le_refl _))).2.symm
  id_res _ _ := rfl
  mul_res := by
    intro x y f p q h
    change Chain A (Shape.len y) at p q
    let g := Hom.outer f
    have u : fits B (p.res g) (q.res g) := T.pair h _ _ _ _
    apply Chain.ext
    intro i j a b
    exact (T.part h _ _ (g.mono i j (Nat.le_trans a b) b a) (g.bound _ b)).trans
      (T.part u i j a b).symm

end Stack
end WeakUnits.Interval
