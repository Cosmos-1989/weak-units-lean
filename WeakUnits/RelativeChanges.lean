module
public import WeakUnits.RelativeClassLifts

@[expose] public section

/-! # Changing a fibrant replacement while fixing the original subspace -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {B : Space.{u} n} {A : Part B} {X Y Z : Space.{1} n} {x : Hom A.obj X}
namespace Ext
variable {u : Hom A.obj Y} {f : Hom X Y}

def transport (e : x.comp f = u) (a : Ext A x) : Ext A u :=
  ⟨(map f a).val,(map f a).property.trans e⟩

theorem mapped (e : x.comp f = u) {a b : Ext A x} (v : Rel a b) :
    Rel (transport e a) (transport e b) := by
  cases e
  exact v.map _

def along (e : x.comp f = u) : classes A x → classes A u :=
  Quotient.lift (fun a => Quotient.mk _ (transport e a)) (fun _ _ h => Quotient.sound (mapped e h))

theorem along_iff (e : x.comp f = u) :
    (Function.Injective (along e) ∧ Function.Surjective (along e)) ↔ Bijective A x f := by
  cases e
  exact Iff.rfl

variable {i : Hom X Y} {j : Hom X Z}
    (d : Anodyne i) (fy : Fibrant Y)

include d fy in
theorem fixed {r : Hom Y Y} (e : i.comp r = i) (a b : Ext A (x.comp i))
    (l : a.val.comp r = b.val) : Rel a b := by
  have sq {p m} (t : (boundary n).obj.pt p m) (y : X.pt p m) :
      ((forget X).comp i).app (t.val,y) = (endpoint (Hom.id Y) r).app (t,i.app y) := by
    change i.app y = (chooseEnd (Hom.id Y) r (t.val.app 0)).app (i.app y)
    unfold chooseEnd
    split
    · rfl
    exact (app_eq e y).symm
  obtain ⟨w,h,g⟩ := d.relative fy (boundary n) ((forget X).comp i) (endpoint (Hom.id Y) r) sq
  refine .step ⟨(cyl a.val).comp w,Hom.ext (fun z => g ⟨atTime 0 _,fun _ => rfl⟩ _),
    Hom.ext (fun z => (g ⟨atTime 1 _,fun _ => rfl⟩ (a.val.app z)).trans (app_eq l z)),?_⟩
  apply Hom.ext
  intro p m z
  change w.app (z.1,a.val.app z.2.val) = i.app (x.app z.2)
  exact (congrArg (fun y => w.app (z.1,y)) (app_eq a.property z.2)).trans (h _ _)

include d fy in
theorem composite {m : Hom Y Z} {q : Hom Z Y} (e : i.comp m = j) (t : j.comp q = i)
    (x : Hom A.obj X) :
    Function.LeftInverse (along (x := x.comp j) (u := x.comp i) (congrArg (Hom.comp x) t) (f := q))
      (along (x := x.comp i) (u := x.comp j) (congrArg (Hom.comp x) e) (f := m)) := by
  intro u
  induction u using Quotient.inductionOn with | _ a =>
  have eq : i.comp (m.comp q) = i := (congrArg (fun b => Hom.comp b q) e).trans t
  exact Quotient.sound (fixed d fy eq a _ rfl).symm

include d fy in
theorem change (dj : Anodyne j) (fz : Fibrant Z) {m : Hom Y Z} (e : i.comp m = j)
    (x : Hom A.obj X) : Bijective A (x.comp i) m := by
  obtain ⟨q,t⟩ := Anodyne.extend dj fy i
  apply (along_iff (x := x.comp i) (u := x.comp j) (f := m) (congrArg (Hom.comp x) e)).mp
  exact ⟨(composite d fy e t x).injective,fun y => ⟨_,composite dj fz t e x y⟩⟩

end Ext

end
end WeakUnits.Rezk.Kan
