module
public import WeakUnits.TransferCore
public import WeakUnits.GlobularBound

@[expose] public section

/-! # Assembling labels on the proper part from its inert faces -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

namespace Wall
variable {S : Support C} {x y z : C.Obj} {K : SetPre C}

structure Data (S : Support C) (x : C.Obj) (K : SetPre C) where
  val : ∀ {g} (i : C.hom g x), S.inert i → (S.proper x).has i → K.obj g
  res : ∀ {g t} (i : C.hom g x) (j : C.hom t x) u v h k (p : C.hom g t),
    C.mul p j = i → val i u h = K.res p (val j v k)

theorem support (S : Support C) (x : C.Obj) : S.Supported (S.proper x) := by
  intro y f h
  change S.size (S.image (S.embed f)) < S.size x
  rw [(S.embed_eq (S.spec f).2.1).1]
  exact h

namespace Data
variable (a : Data S x K)

def label : Label (S.proper x) K where
  val f h := K.res (S.principal f) (a.val (S.embed f) (S.spec f).2.1 (support S x f h))
  natural := by
    intro y z f g h
    obtain ⟨d,w,e⟩ := S.pre f g
    have t := a.res _ _ (S.spec (C.mul f g)).2.1 (S.spec g).2.1
      (support S x _ ((S.proper x).stable f h)) (support S x _ h) d e
    exact (congrArg (K.res (S.principal (C.mul f g))) t).trans
      ((K.comp _ _ _).trans ((congrArg (fun u => K.res u _) (S.principal_pre f g e)).trans
        (K.comp _ _ _).symm))

theorem read (i : C.hom y x) (p : S.inert i) (h : (S.proper x).has i) :
    a.label.val i h = a.val i p h :=
  (a.res _ _ p (S.spec i).2.1 h (support S x i h) _ (S.spec i).2.2).symm

end Data

theorem ext {a b : Label (S.proper x) K}
    (e : ∀ {g} (f : C.hom g x), S.inert f → ∀ h, a.val f h = b.val f h) :
    a = b := by
  apply Label.ext
  intro y f h
  have u := support S x f h
  have s := S.spec f
  exact (a.congr h _ s.2.2.symm).trans ((a.natural (S.principal f) (S.embed f) u).trans
    ((congrArg (K.res (S.principal f)) (e _ s.2.1 u)).trans
      ((b.natural _ _ u).symm.trans (b.congr _ h s.2.2))))

end Wall


end Augmented
end
end WeakUnits.Theta.Positive
