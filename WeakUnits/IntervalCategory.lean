module
public import WeakUnits.ThetaSupportWreath

@[expose] public section

/-! # Nerves of categories with a set of arrows

Using the set of all arrows makes restrictions along maps of ordinals
literal index substitutions. Multiplication is used only on matching pairs.
-/
namespace WeakUnits.Interval
open Pasting
variable {C : Type}

structure Category (C : Type) where
  Obj : Type
  src : C → Obj
  dst : C → Obj
  unit : Obj → C
  mul : C → C → C
  src_unit : ∀ x, src (unit x) = x
  dst_unit : ∀ x, dst (unit x) = x
  source : ∀ {a b}, dst a = src b → src (mul a b) = src a
  target : ∀ {a b}, dst a = src b → dst (mul a b) = dst b
  left : ∀ a, mul (unit (src a)) a = a
  right : ∀ a, mul a (unit (dst a)) = a
  assoc : ∀ {a b c}, dst a = src b → dst b = src c → mul (mul a b) c = mul a (mul b c)

namespace Category
variable (A : Category C)

def Seq (a b c : C) : Prop := A.dst a = A.src b ∧ A.mul a b = c
def Idle (a : C) := a = A.unit (A.src a)

variable {A} {a b c d e : C}

theorem Seq.src (h : A.Seq a b c) : A.src c = A.src a := h.2 ▸ A.source h.1
theorem Seq.dst (h : A.Seq a b c) : A.dst c = A.dst b := h.2 ▸ A.target h.1
theorem Seq.det (h : A.Seq a b c) (g : A.Seq a b d) : c = d := h.2.symm.trans g.2

theorem Seq.reassoc (h : A.Seq a b d) (g : A.Seq b c e) : A.Seq d c (A.mul a e) :=
  ⟨h.dst.trans g.1,by rw [← h.2,← g.2,A.assoc h.1 g.1]⟩

theorem Idle.equal (h : A.Idle a) : A.dst a = A.src a :=
  (congrArg A.dst h).trans (A.dst_unit _)

theorem Idle.dst (h : A.Idle a) : a = A.unit (A.dst a) := by rw [h.equal]; exact h
theorem Seq.left (h : A.Seq a b c) (e : A.Idle a) : b = c :=
  (A.left b).symm.trans (by rw [← h.1,← e.dst]; exact h.2)
theorem Seq.right (h : A.Seq a b c) (e : A.Idle b) : a = c :=
  (A.right a).symm.trans (by rw [h.1,← (show b = _ from e)]; exact h.2)

variable (A)
theorem idle_unit (x) : A.Idle (A.unit x) := by unfold Idle; rw [A.src_unit]

theorem before (a) : A.Seq (A.unit (A.src a)) a a := ⟨A.dst_unit _,A.left _⟩
theorem after (a) : A.Seq a (A.unit (A.dst a)) a := ⟨(A.src_unit _).symm,A.right _⟩

end Category

structure Chain (A : Category C) (n : Nat) where
  part : ∀ i j : Nat, i ≤ j → j ≤ n → C
  idle : ∀ i hi, A.Idle (part i i (Nat.le_refl i) hi)
  join : ∀ i j k (ij : i ≤ j) (jk : j ≤ k) (hk : k ≤ n),
    A.Seq (part i j ij (Nat.le_trans jk hk)) (part j k jk hk)
      (part i k (Nat.le_trans ij jk) hk)

namespace Chain
variable {A : Category C} {m n k : Nat} (p : Chain A n)

def total := p.part 0 n (Nat.zero_le _) (Nat.le_refl _)
def edge (i : Fin n) := p.part i.val (i.val+1) (Nat.le_succ _) i.isLt
def edges := List.ofFn p.edge

theorem len : p.edges.length = n := List.length_ofFn
theorem cut (i) (hi : i ≤ n) : A.Seq (p.part 0 i (Nat.zero_le _) hi)
    (p.part i n hi (Nat.le_refl _)) p.total :=
  p.join 0 i n (Nat.zero_le _) hi (Nat.le_refl _)

theorem congr {i j k l} (e : i = k) (h : j = l) {a b c d} :
    p.part i j a b = p.part k l c d := by subst_vars; rfl

theorem ext {p q : Chain A n} (h : ∀ i j a b, p.part i j a b = q.part i j a b) :
    p = q := by
  cases p
  cases q
  cases funext fun i => funext fun j => funext fun a => funext (h i j a)
  rfl

def res (f : Arrow m n) (p : Chain A n) : Chain A m where
  part i j h t := p.part _ _ (f.mono i j (Nat.le_trans h t) t h) (f.bound _ t)
  idle i t := p.idle _ (f.bound i t)
  join _ _ _ a b c := p.join _ _ _ (f.mono _ _ _ _ a) (f.mono _ _ _ _ b) (f.bound _ c)

theorem res_id : p.res (Arrow.ident _) = p := rfl
theorem res_mul (g : Arrow k m) (f : Arrow m n) : (p.res f).res g = p.res (g.comp f) := rfl

theorem res_active {f : Arrow m n} (h : Theta.Support.Ordinal.Active f) :
    (p.res f).total = p.total := p.congr h.1 h.2

def point (A : Category C) (x : A.Obj) (n : Nat) : Chain A n where
  part _ _ _ _ := A.unit x
  idle _ _ := A.idle_unit _
  join _ _ _ _ _ _ := by simpa only [A.src_unit] using A.before (A.unit x)

end Chain
end WeakUnits.Interval
