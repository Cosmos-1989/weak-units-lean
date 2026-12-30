module
public import WeakUnits.StrictSourceProducts
public import WeakUnits.FiniteRealization
public import WeakUnits.TranslationTransport

@[expose] public section

/-! # Projection comparison for the relative realization of a strict product -/
namespace WeakUnits.Cells.Native.Globular.Products
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Tower Tower.Tensor
noncomputable section
variable {n : Nat} {X Y Z W : Model n}

open Pasting (HEquiv Homotopic)
open Pasting.Coordinates (joint)

section
variable {K A B C D : Pasting.Simp}

theorem together {a c : Pasting.Map K A} {b d : Pasting.Map K B}
    (p : Homotopic a c) (q : Homotopic b d) : Homotopic (joint a b) (joint c d) :=
  (Pasting.Translation.paired p b).trans
    ((Pasting.Translation.paired q c).post
      (⟨Prod.swap,fun _ _ => rfl⟩ : Pasting.Map (Theta.times B A) (Theta.times A B)))

def cross (f : Pasting.Map A C) (g : Pasting.Map B D) :
    Pasting.Map (Theta.times A B) (Theta.times C D) :=
  joint ((Pasting.Coordinates.base A B).thenMap f) ((Pasting.Coordinates.read A B).thenMap g)

theorem cross_equiv {f : Pasting.Map A C} {g : Pasting.Map B D}
    (e : HEquiv f) (d : HEquiv g) : HEquiv (cross f g) := by
  obtain ⟨u,s,t⟩ := e
  obtain ⟨v,p,q⟩ := d
  exact ⟨cross u v, together (s.pre (Pasting.Coordinates.base A B))
    (p.pre (Pasting.Coordinates.read A B)), together (t.pre (Pasting.Coordinates.base C D))
    (q.pre (Pasting.Coordinates.read C D))⟩

end

def arrow (X Y : Model n) :=
  (first X Y).send.pair (second X Y).send

theorem pointwise (X Y : Model n) : Realization.Pointwise (arrow X Y) := by
  unfold arrow first second
  erw [Arrow.send_pack, Arrow.send_pack]
  exact Tensor.realization (base n) (base n) X.property Y.property .unit

theorem natural (p : Arrow X Z) (q : Arrow Y W) :
    (onArrows p q).send.thenMap (arrow Z W) =
      ((first X Y).send.thenMap p.send).pair ((second X Y).send.thenMap q.send) := by
  have e := projections ((first X Y).seq p) ((second X Y).seq q)
  have a := congrArg Arrow.send e.1
  have b := congrArg Arrow.send e.2
  rw [Arrow.compose, Arrow.compose] at a b
  exact congr (congrArg Transform.pair a) b

theorem weak (p : Arrow X Z) (q : Arrow Y W) (e : p.read.DK) (d : q.read.DK) :
    (onArrows p q).read.DK := by
  apply (Arrow.criterion _).mp
  intro i
  apply HEquiv.cancel_right (pointwise Z W i)
  change HEquiv (((onArrows p q).send.thenMap (arrow Z W)).val i)
  rw [natural]
  exact (pointwise X Y i).comp (cross_equiv ((Arrow.criterion p).mpr e i)
    ((Arrow.criterion q).mpr d i))

end
end WeakUnits.Cells.Native.Globular.Products
