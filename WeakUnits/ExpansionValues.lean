module
public import WeakUnits.ActiveLift

@[expose] public section

/-! # Compatibility wherever the active images of two globes meet -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {p : NatMap K L} {f : C.hom x y} {r : K.obj x} {s : L.obj y}


variable {j : C.hom g y} {i : C.hom u x}
namespace Pieces
variable (d : Pieces S p f r s)


noncomputable def eval (a : Occurs S f j) : K.obj g :=
  K.res a.covers.choose (d.part a.small a.inert)

theorem eval_eq (a : Occurs S f j) (l : C.hom g (S.image (C.mul a.cell f)))
    (h : C.mul l (S.embed (C.mul a.cell f)) = j) :
    d.eval a = K.res l (d.part a.small a.inert) :=
  congrArg (fun e => K.res e _) (S.mono (S.spec _).2.1 (a.covers.choose_spec.trans h.symm))

theorem below (a b : Occurs S f j) (h : a.Sub b) : d.eval a = d.eval b := by
  obtain ⟨k,e⟩ := h
  have v : ∃ u, C.mul u (S.embed (C.mul b.cell f)) = S.embed (C.mul a.cell f) := by
    rw [← e,C.assoc]
    obtain ⟨u,_,t⟩ := S.pre k (C.mul b.cell f)
    exact ⟨u,t⟩
  obtain ⟨u,z⟩ := v
  have g := d.comp a.small a.inert b.small b.inert k e z
  unfold eval
  rw [← g,K.comp]
  exact (d.eval_eq b _ (by rw [C.assoc,z]; exact a.covers.choose_spec)).symm

variable (c : ∀ {g} (j : C.hom g y), S.globe g → S.inert j → Connected S f j)

noncomputable def value (j : C.hom g y) (h : S.globe g) (a : S.inert j) : K.obj g :=
  (c j h a (d.eval) d.below).choose

theorem by_part (h : S.globe g) (a : S.inert j) (l : S.globe u) (w : S.inert i)
    (v : C.hom g (S.image (C.mul i f))) (e : C.mul v (S.embed (C.mul i f)) = j) :
    d.value c j h a = K.res v (d.part l w) := by
  let t : Occurs S f j := ⟨u,i,l,w,v,e⟩
  exact ((c j h a d.eval d.below).choose_spec t).symm.trans (d.eval_eq t v e)

include c in
theorem occurs (h : S.globe g) (a : S.inert j) : Nonempty (Occurs S f j) := by
  apply Classical.byContradiction
  intro v
  obtain ⟨x,_⟩ := c j h a (D := Empty) (fun b => False.elim (v ⟨b⟩))
    (fun b => False.elim (v ⟨b⟩))
  exact nomatch x

noncomputable def target : Core S y K where
  val := d.value c
  res := by
    intro g t i j h k a w z e
    obtain ⟨b⟩ := occurs c k w
    obtain ⟨v,q⟩ := b.covers
    have u := d.by_part c k w b.small b.inert v q
    have l : C.mul (C.mul z v) (S.embed (C.mul b.cell f)) = i := by rw [C.assoc,q,e]
    rw [u,K.comp]
    exact d.by_part c h a b.small b.inert _ l
end Pieces
end Expansion
end WeakUnits.Theta
