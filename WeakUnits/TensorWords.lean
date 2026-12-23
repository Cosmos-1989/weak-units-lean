module
public import WeakUnits.TensorReductionArrows

@[expose] public section

/-! # A strict two-dimensional selector indexed by positive word lengths -/
namespace WeakUnits.Ordinary.Tensor
universe u v
noncomputable section
variable {C : Category.{u,v}} {T : Tensor C} {e : C.Obj}

def chain (r : T.Reduction e) : Nat → T.Reduction e
  | 0 => r
  | i+1 => (chain r i).prod r

theorem chain_mul (r : T.Reduction e) (i j : Nat) :
    chain r (i+j+1) = (chain r i).prod (chain r j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (chain r (i+j+1)).prod r = _
    rw [ih,Reduction.assoc]
    rfl

theorem chain_tensor (r : T.Reduction e) (k : T.Cancellable e) (a b c d : Nat) :
    HEq (T.map ((chain r a).arrow (chain r b) k) ((chain r c).arrow (chain r d) k))
      ((chain r (a+c+1)).arrow (chain r (b+d+1)) k) := by
  rw [chain_mul,chain_mul]
  exact heq_of_eq ((chain r a).arrow_prod _ _ _ _)

/-- Index i denotes the word of length i+1. The arrows form the strict image
of the indiscrete category on these words, compatible with concatenation. -/
theorem word_selector (T : Tensor C) (e : C.Obj) (m : Iso C (T.obj e e) e)
    (k : T.Cancellable e) :
    ∃ (w : Nat → C.Obj) (f : ∀ i j, C.Hom (w i) (w j)),
      w 0 = e ∧ (∀ i j, w (i+j+1) = T.obj (w i) (w j)) ∧
      (∀ i, f i i = C.one (w i)) ∧
      (∀ i j k, C.mul (f i j) (f j k) = f i k) ∧
      ∀ i j r s, HEq (T.map (f i j) (f r s)) (f (i+r+1) (j+s+1)) := by
  let r : T.Reduction e := ⟨e,m⟩
  exact ⟨fun i => (chain r i).base,fun i j => (chain r i).arrow (chain r j) k,
    rfl,fun i j => congrArg Reduction.base (chain_mul r i j),
    fun i => (chain r i).arrow_one k,fun i j l => (chain r i).arrow_seq _ _ k,
    chain_tensor r k⟩

end
end WeakUnits.Ordinary.Tensor
