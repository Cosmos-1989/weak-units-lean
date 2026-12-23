module
public import WeakUnits.TensorReductions

@[expose] public section

/-! # Compatibility of the unique reduction arrows with both products -/
namespace WeakUnits.Ordinary
universe u v
noncomputable section


namespace Tensor
variable {C : Category.{u,v}} (T : Tensor C)


def Cancellable (e : C.Obj) : Prop :=
  ∀ a b, Function.Injective (fun f : C.Hom a b => T.map f (C.one e)) ∧
    Function.Surjective (fun f : C.Hom a b => T.map f (C.one e))

namespace Reduction
variable {T} {e : C.Obj} (x y z : T.Reduction e)

def Fits (p : C.Hom x.base y.base) :=
  C.mul (T.map p (C.one e)) y.norm.to = x.norm.to

theorem self : x.Fits x (C.one x.base) := by
  unfold Fits
  rw [T.one,C.left]

theorem seq {p : C.Hom x.base y.base} {q : C.Hom y.base z.base}
    (a : x.Fits y p) (b : y.Fits z q) : x.Fits z (C.mul p q) := by
  have t := T.mul p q (C.one e) (C.one e)
  rw [C.left] at t
  unfold Fits at *
  rw [t,C.assoc,b,a]

theorem tensor {u v : T.Reduction e}
    {p : C.Hom x.base y.base} {q : C.Hom u.base v.base}
    (a : x.Fits y p) (b : u.Fits v q) : (x.prod u).Fits (y.prod v) (T.map p q) := by
  have r : C.mul (T.map p (T.map q (C.one e))) (C.mul (T.map (C.one y.base) v.norm.to) y.norm.to)
      = C.mul (T.map (C.one x.base) u.norm.to) x.norm.to := by
    unfold Fits at a b
    rw [← C.assoc,← T.mul,C.right,b,← a,← C.assoc,← T.mul,C.left,C.right]
  apply eq_of_heq
  exact (heq_mul (T.assoc x.base u.base e) (T.assoc y.base v.base e) rfl
    (T.assoc_map p q (C.one e)) (y.prod_to v)).trans
      ((heq_of_eq r).trans (x.prod_to u).symm)

variable (c : T.Cancellable e)
include c

theorem exists_fit : ∃ f, x.Fits y f := by
  obtain ⟨f,g⟩ := (c x.base y.base).2 (C.mul x.norm.to y.norm.inv)
  refine ⟨f,?_⟩
  unfold Fits
  dsimp only at g
  rw [g,C.assoc,y.norm.counit,C.right]

theorem unique {p q : C.Hom x.base y.base} (a : x.Fits y p) (b : x.Fits y q) : p = q :=
  (c _ _).1 (y.norm.cancel (a.trans b.symm))

def arrow (c : T.Cancellable e) := (x.exists_fit y c).choose

theorem fits : x.Fits y (x.arrow y c) := (x.exists_fit y c).choose_spec

theorem arrow_one : x.arrow x c = C.one x.base := x.unique x c (x.fits x c) x.self

theorem arrow_seq : C.mul (x.arrow y c) (y.arrow z c) = x.arrow z c :=
  x.unique z c (x.seq y z (x.fits y c) (y.fits z c)) (x.fits z c)

theorem arrow_prod (u v : T.Reduction e) :
    T.map (x.arrow y c) (u.arrow v c) = (x.prod u).arrow (y.prod v) c :=
  (x.prod u).unique _ c (x.tensor y (x.fits y c) (u.fits v c)) ((x.prod u).fits _ c)

end Reduction

end Tensor
end
end WeakUnits.Ordinary
