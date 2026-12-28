module
public import WeakUnits.RelativeLiftingFamilies
public import WeakUnits.LargeHomotopyLift

@[expose] public section

/-! # A single homotopy between lifts fixed on the boundary and over the base -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
universe u v w z r
variable {n : Nat} {A : Space.{u} n} {B : Space.{v} n} {X : Space.{w} n}
    {Y : Space.{z} n} {T : Space.{r} n} {i : Hom A B} {f : Hom X Y}

/-- An actual cylinder, fixed simultaneously over the base and on the subobject. -/
structure SameLift (i : Hom A B) (f : Hom X Y) (a b : Hom B X) : Prop where
  path : ∃ w : Hom (cylinder B) X, evaluate w 0 = a ∧ evaluate w 1 = b ∧
    w.comp f = (forget B).comp (a.comp f) ∧
    (prodMap (Hom.id (time n)) i).comp w = (forget A).comp (i.comp a)

theorem SameLift.homotopic {a b : Hom B X} (h : SameLift i f a b) : Homotopic a b := by
  obtain ⟨w,l,r,_⟩ := h.path
  exact .of_edge w l r

theorem Trivial.stationary (d : Trivial f) (m : Mono i) {a b : Hom B X}
    (h : i.comp a = i.comp b) (k : a.comp f = b.comp f) :
    SameLift i f a b := by
  let l := (forget A).comp (i.comp a)
  let r := (forget B).comp (a.comp f)
  have s {p j} (t : (boundary n).obj.pt p j) (x : A.pt p j) :
      (endpoint a b).app (t,i.app x) = l.app (t.val,x) := by
    change (chooseEnd a b (t.val.app 0)).app (i.app x) = a.app (i.app x)
    unfold chooseEnd
    split
    · rfl
    exact app_eq h.symm x
  have v {p j} (t : (boundary n).obj.pt p j) (x : B.pt p j) :
      f.app ((endpoint a b).app (t,x)) = r.app (t.val,x) := by
    change f.app ((chooseEnd a b (t.val.app 0)).app x) = f.app (a.app x)
    unfold chooseEnd
    split
    · rfl
    exact app_eq k.symm x
  obtain ⟨w,e,j,u⟩ := d.relative m (boundary n) (endpoint a b) l r s v (fun _ _ => rfl)
  exact ⟨w,Hom.ext fun x => j ⟨atTime 0 _,fun _ => rfl⟩ x,
    Hom.ext fun x => j ⟨atTime 1 _,fun _ => rfl⟩ x,e,Hom.ext fun x => u x.1 x.2⟩

end
end WeakUnits.Rezk.Kan
