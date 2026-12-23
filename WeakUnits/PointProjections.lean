module
public import WeakUnits.SelectorProduct

@[expose] public section

/-! # Products with a strictly terminal marked diagram -/
namespace WeakUnits.Theta.Positive
open Site
open Disks (globes)
open Realization (realize insert send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (IsPoint)
open Pasting.Coordinates (joint)
noncomputable section
namespace Selector
open Assembly (pairMarks Realized)
variable {n : Nat} {P Q R S : Space (site n)}
  {A : Marking (globes n) P} {B : Marking (globes n) Q}


theorem Point.product_left (c : Point A) (v : ((realize A).obj (theta n).pt).obj 0)
    (w : Pointwise (send (second A B))) : Compatible A B :=
  compatible_iff.mpr fun t => HEquiv.cancel_right ((c t).read (extend A v t) _) (w t)

theorem Point.product_right (c : Point B) (v : ((realize B).obj (theta n).pt).obj 0)
    (w : Pointwise (send (first A B))) : Compatible A B :=
  compatible_iff.mpr fun t =>
    Pasting.Translation.flip (p := (send (second A B)).val t) (q := (send (first A B)).val t)
      (HEquiv.cancel_right ((c t).read (extend B v t) _) (w t))

structure Terminal (A : Marking (globes n) P) where
  atLevel : ∀ t m, (P.obj t).obj m
  all_eq : ∀ t m (a b : (P.obj t).obj m), a = b
  marks : ∀ i v, A.has i v
  point : Point A

namespace Terminal
variable (r : Terminal A) (B : Marking (globes n) Q)

def drop : Marking.Hom B A where
  map := ⟨fun t => ⟨fun _ => r.atLevel t _,fun _ _ => r.all_eq _ _ _ _⟩,
    fun _ _ _ => r.all_eq _ _ _ _⟩
  keep i _ _ := r.marks i _

def before : Marking.Hom B (pairMarks A B) :=
  ⟨(r.drop B).map.pair (Marking.Hom.unit B).map,fun _ _ h => ⟨r.marks _ _,h⟩⟩

def after : Marking.Hom B (pairMarks B A) :=
  ⟨(Marking.Hom.unit B).map.pair (r.drop B).map,fun _ _ h => ⟨h,r.marks _ _⟩⟩

theorem inverse (f : Marking.Hom A B) (g : Marking.Hom B A)
    (e : f.seq g = Marking.Hom.unit _) (d : g.seq f = Marking.Hom.unit _) :
    Pointwise (send f) := by
  have l := Realization.send_comp f g
  have h := Realization.send_comp g f
  rw [e,Realization.send_unit] at l
  rw [d,Realization.send_unit] at h
  intro t
  exact ⟨(send g).val t,Pasting.Homotopic.of_eq (congrArg (fun q => Transform.val q t) l.symm),
    Pasting.Homotopic.of_eq (congrArg (fun q => Transform.val q t) h.symm)⟩

include r

theorem left : Compatible A B := by
  apply r.point.product_left (((insert A).val _).app (m := 0) (r.atLevel _ 0))
  apply inverse B (second A B) (r.before B) _ rfl
  exact Marking.Hom.ext (Mor.ext fun _ _ _ => Prod.ext (r.all_eq _ _ _ _) rfl)

theorem right : Compatible B A := by
  apply r.point.product_right (((insert A).val _).app (m := 0) (r.atLevel _ 0))
  apply inverse B (first B A) (r.after B) _ rfl
  exact Marking.Hom.ext (Mor.ext fun _ _ _ => Prod.ext rfl (r.all_eq _ _ _ _))

end Terminal

end Selector
end
end WeakUnits.Theta.Positive
