module
public import WeakUnits.LargeVerticalPaths

@[expose] public section

/-! # Extending a whole comparison through the vertical replacement -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}

def chooseEnd (f g : Hom A B) (i : Fin 2) := if i.val = 0 then f else g

def endpoint (f g : Hom A B) : Hom (prod (boundary n).obj A) B where
  app t := (chooseEnd f g (t.1.val.app 0)).app t.2
  nat := by
    rintro p q k l a s ⟨⟨t,h⟩,x⟩
    change (chooseEnd f g (t.app (s.app 0))).app (A.res a s x) = B.res a s ((chooseEnd f g (t.app 0)).app x)
    rw [show t.app (s.app 0) = t.app 0 from h _,Hom.nat]

theorem constant {t : Delta k 1} (h : Const t) : t = atTime (t.app 0) k :=
  Delta.ext fun i => h i

variable {i : Hom A B} {Y : Space.{1} n} (j : Anodyne i) (d : Fibrant Y)
include j d

theorem Anodyne.edge {f g : Hom B Y} (h : Hom (cylinder A) Y)
    (a : evaluate h 0 = i.comp f) (b : evaluate h 1 = i.comp g) :
    Homotopic f g := by
  have c {p k} (t : (boundary n).obj.pt p k) (x : A.pt p k) :
      h.app (t.val,x) = (endpoint f g).app (t,i.app x) := by
    have v : t.val.app 0 = 0 ∨ t.val.app 0 = 1 := (fun i : Fin 2 => show i = 0 ∨ i = 1 from by omega) _
    change h.app (t.val,x) = (chooseEnd f g (t.val.app 0)).app (i.app x)
    rcases v with v|v
    · rw [v,(constant t.property).trans (congrArg (fun l => atTime l k) v)]
      exact app_eq a _
    rw [v,(constant t.property).trans (congrArg (fun l => atTime l k) v)]
    exact app_eq b _
  obtain ⟨m,_,e⟩ := j.relative d (boundary n) h (endpoint f g) c
  exact .of_edge m (Hom.ext fun x => e ⟨atTime 0 _,fun _ => rfl⟩ x)
    (Hom.ext fun x => e ⟨atTime 1 _,fun _ => rfl⟩ x)

theorem Anodyne.reflect {f g : Hom B Y} (h : Homotopic (i.comp f) (i.comp g)) :
    Homotopic f g := by
  have lift {a b : Hom A Y} (p : Homotopic a b) :
      ∀ (r s : Hom B Y), a = i.comp r → b = i.comp s → Homotopic r s := by
    induction p with
    | edge h => exact fun _ _ l u => j.edge d h l u
    | refl a =>
      exact fun _ _ l u => j.edge d ((forget _).comp a) l u
    | symm _ ih => exact fun _ _ l u => (ih _ _ u l).symm
    | @trans a b c _ _ ih jh =>
      obtain ⟨t,e⟩ := j.extend d b
      exact fun _ _ l u => (ih _ _ l e.symm).trans (jh _ _ e.symm u)
  exact lift h f g rfl rfl

end
end WeakUnits.Rezk.Kan
