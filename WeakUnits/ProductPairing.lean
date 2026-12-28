module
public import WeakUnits.TowerProduct

@[expose] public section

/-! # Pairing two maps into a product over arbitrary reindexed boundaries -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

variable {E : Type} {K : Signature E d w} {l : FaceMap K R} {f : FaceMap R S} {g : FaceMap R T}
    {X : Tower w K n} {U : Tower w S n} {V : Tower w T n}

def join {A : Layer S} {L : Layer T} {P : Layer K}
    (s : Step (l.seq f) P A) (t : Step (l.seq g) P L) : Step l P (pair f g A L) where
  val a x := (s.val a x,t.val a x)
  mult p x y := Prod.ext (s.mult p x y) (t.mult p x y)

def zip (s : Strict (l.seq f) X U) (t : Strict (l.seq g) X V) :
    Strict l X (product f g U V).obj := by
  induction X generalizing B C D with
  | last =>
    cases s with
    | last m =>
      cases t with
      | last r => exact .last (join (l := l) (f := f) (g := g) m r)
  | step h P W ih =>
    cases s with
    | @step _ _ _ _ _ _ _ _ _ A _ U m u =>
      cases t with
      | @step _ _ _ _ _ _ _ _ _ L _ V r v =>
        let z := join (l := l) (f := f) (g := g) m r
        exact .step z (ih (l := z.next) (f := (first f g A L).next)
          (g := (second f g A L).next) u v)

end
end WeakUnits.Cells.Native.Tower.Tensor
