module
public import WeakUnits.RelativeChanges

@[expose] public section

/-! # The canonical action of a weak equivalence on relative homotopy classes -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {B : Space.{u} n} {A : Part B} {X Y Z : Space.{1} n} {x : Hom A.obj X}
variable {f : Hom X Y}

def through (f : Hom X Y) : Hom (fibrant X) (total f) :=
  (Anodyne.extend (eta_anodyne X) (total_fibrant f) (enter f)).choose

theorem through_spec (f : Hom X Y) : (eta X).comp (through f) = enter f :=
  (Anodyne.extend (eta_anodyne X) (total_fibrant f) (enter f)).choose_spec

def realizeMap (f : Hom X Y) := (through f).comp (compare f)

theorem naturality (f : Hom X Y) : (eta X).comp (realizeMap f) = f.comp (eta Y) :=
  congrArg (fun i => Hom.comp i (compare f)) (through_spec f)

namespace Ext
variable {u : Hom A.obj Y} {i : Hom X Y} {r s : Hom Y Z} {v : Hom A.obj Z}

theorem rigid (d : Anodyne i) (fz : Fibrant Z) (e : i.comp r = i.comp s)
    (x : Hom A.obj X) (a : (x.comp i).comp r = v) (b : (x.comp i).comp s = v) :
    along a = along b := by
  funext w
  induction w using Quotient.inductionOn with | _ t =>
  have sq {p m} (j : (boundary n).obj.pt p m) (y : X.pt p m) :
      ((forget X).comp (i.comp r)).app (j.val,y) = (endpoint r s).app (j,i.app y) := by
    change r.app (i.app y) = (chooseEnd r s (j.val.app 0)).app (i.app y)
    unfold chooseEnd
    split
    · rfl
    exact app_eq e y
  obtain ⟨h,k,g⟩ := d.relative fz (boundary n) ((forget X).comp (i.comp r)) (endpoint r s) sq
  apply Quotient.sound
  refine Rel.step ⟨(cyl t.val).comp h,Hom.ext (fun y => g ⟨atTime 0 _,fun _ => rfl⟩ _),
    Hom.ext (fun y => g ⟨atTime 1 _,fun _ => rfl⟩ _),?_⟩
  apply Hom.ext
  intro p m z
  change h.app (z.1,t.val.app z.2.val) = v.app z.2
  exact ((congrArg (fun y => h.app (z.1,y)) (app_eq t.property z.2)).trans (k _ _)).trans
    (app_eq a z.2)

theorem comparison (d : Trivial (compare f)) (A : Part B) (x : Hom A.obj X) :
    Bijective A (x.comp (eta X)) (realizeMap f) :=
  compose (change (eta_anodyne _) (isFibrant _) (enter_anodyne f)
    (total_fibrant f) (through_spec f) x) (bijective _ _ d)

def derived (A : Part B) (x : Hom A.obj X) (f : Hom X Y) :
    classes A (x.comp (eta X)) → classes A (x.comp (f.comp (eta Y))) :=
  along (f := realizeMap f) (x := x.comp (eta X)) (congrArg (Hom.comp x) (naturality f))

theorem derived_bijective (d : Trivial (compare f)) (A : Part B) (x : Hom A.obj X) :
    Function.Injective (derived A x f) ∧ Function.Surjective (derived A x f) :=
  (along_iff (f := realizeMap f) (x := x.comp (eta X))
    (congrArg (Hom.comp x) (naturality f))).mpr (comparison d A x)

end Ext

end
end WeakUnits.Rezk.Kan
