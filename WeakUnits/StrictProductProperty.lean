module
public import WeakUnits.ProductPairing

@[expose] public section

/-! # The universal property with prescribed action on boundaries -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

variable {E : Type} {K : Signature E d w} {l : FaceMap K R} {f : FaceMap R S} {g : FaceMap R T}
    {X : Tower w K n} {U : Tower w S n} {V : Tower w T n}

theorem zip_proj (s : Strict (l.seq f) X U) (t : Strict (l.seq g) X V) :
    (zip (l := l) (f := f) (g := g) s t).seq (product f g U V).fst = s ∧
    (zip (l := l) (f := f) (g := g) s t).seq (product f g U V).snd = t := by
  induction X generalizing B C D with
  | last =>
    cases s with
    | last m =>
      cases t with
      | last r => exact ⟨rfl,rfl⟩
  | step h P W ih =>
    cases s with
    | @step _ _ _ _ _ _ _ _ _ A _ U m u =>
      cases t with
      | @step _ _ _ _ _ _ _ _ _ L _ V r v =>
        let z := join (l := l) (f := f) (g := g) m r
        have k := ih (l := z.next) (f := (first f g A L).next) (g := (second f g A L).next) u v
        exact ⟨congrArg (Strict.step m) k.1,congrArg (Strict.step r) k.2⟩

theorem zip_eta (u : Strict l X (product f g U V).obj) :
    zip (l := l) (f := f) (g := g) (u.seq (product f g U V).fst) (u.seq (product f g U V).snd)
      = u := by
  induction U generalizing C D E with
  | last =>
    cases V with
    | last =>
      cases u with
      | last p => rfl
  | step h A U ih =>
    cases V with
    | step _ L V =>
      cases u with
      | step p u =>
        exact congrArg (Strict.step p) (ih (l := p.next) (f := (first f g A L).next)
          (g := (second f g A L).next) (V := V) u)

theorem unique (s : Strict (l.seq f) X U) (t : Strict (l.seq g) X V)
    (u : Strict l X (product f g U V).obj) (a : u.seq (product f g U V).fst = s)
    (b : u.seq (product f g U V).snd = t) :
    u = zip (l := l) (f := f) (g := g) s t := by
  subst s t
  exact (zip_eta u).symm

end
end WeakUnits.Cells.Native.Tower.Tensor
