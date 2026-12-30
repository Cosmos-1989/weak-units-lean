module
public import WeakUnits.PartitionFibres
public import WeakUnits.TowerLabelSquare

@[expose] public section

/-! # Recognizing a summand of a simplex from any of its restrictions -/
namespace WeakUnits.Theta.Positive
open Pasting (Partition taggedAt)
noncomputable section
variable {I B : Type} {C : Cat} {E : I → Pre C} {Y : B → Pre C}
    {f : I → B} {g : ∀ i, Transform (E i) (Y (f i))}
def Decomposes (f : I → B) (g : ∀ i, Transform (E i) (Y (f i))) : Prop :=
  ∀ t, Partition (E := fun i => (E i).obj t) (Y := fun b => (Y b).obj t) f
    (fun i => (g i).val t)

namespace Decomposes
variable (p : Decomposes f g) {t r : C.Obj} {m : Nat}
include p

theorem locate (u : C.hom r t) {b : B} (x : ((Y b).obj t).obj m) :
    (p r).idx (((Y b).act u).app x) = (p t).idx x := by
  obtain ⟨i,v,e⟩ := (p t).cover x
  cases e
  rw [← (g i).natural]
  exact ((p r).applied i _).trans ((p t).applied i _).symm

theorem recover (i : I) (u : C.hom r t) (x : ((Y (f i)).obj t).obj m)
    (z : ((E i).obj r).obj m) (e : ((Y (f i)).act u).app x = ((g i).val r).app z) :
    ∃ y, ((g i).val t).app y = x := by
  apply (p t).hits
  rw [← p.locate u x,e]
  exact (p r).applied i _

theorem compatible {i j : I} (u v : C.hom r t)
    (x : ((Y (f i)).obj t).obj m) (a : ((E i).obj r).obj m) (z : ((E j).obj r).obj m)
    (l : ((Y (f i)).act u).app x = ((g i).val r).app a)
    (h : taggedAt (Y := fun b => (Y b).obj r) (E := fun i => (E i).obj r) f
      (fun i => (g i).val r) j z = ⟨f i,((Y (f i)).act v).app x⟩) : i = j := by
  have e := (p.locate u x).trans (p.locate v x).symm
  rw [l] at e
  exact ((p r).applied i a).symm.trans (e.trans ((p r).unique_index _ h))

end Decomposes
end
end WeakUnits.Theta.Positive
