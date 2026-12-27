module
public import WeakUnits.LiftedSection

@[expose] public section

/-! # Transporting a fibrewise contraction along an unrestricted path -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {D : Space.{z} n}
    {f : Hom X Y} {i : Fin 2} {S : Part B}

def Centred (f : Hom X Y) (s : Hom Y X) (a : Hom B X) : Prop :=
  ∃ w : Hom (cylinder B) X, evaluate w 0 = a ∧ evaluate w 1 = (a.comp f).comp s ∧
    w.comp f = (forget B).comp (a.comp f)

variable {s : Hom Y X} (e : s.comp f = Hom.id Y)

def sides (s : Hom Y X) (f : Hom X Y) (g : Hom (cylinder B) X) :
    Hom (cylinder (ends B).obj) X where
  app t := (endpoint g ((g.comp f).comp s)).app (⟨t.2.val.1,t.2.property⟩,t.1,t.2.val.2)
  nat a b t := (endpoint g ((g.comp f).comp s)).nat a b
    (⟨t.2.val.1,t.2.property⟩,t.1,t.2.val.2)

def run (f : Hom X Y) (g : Hom (cylinder B) X) : Hom (cylinder (cylinder B)) Y :=
  (cyl (forget B)).comp (g.comp f)

include e

theorem sides_over (g : Hom (cylinder B) X) :
    (sides s f g).comp f = (cyl (incl (ends B))).comp (run f g) := by
  apply Hom.ext
  rintro p k ⟨t,⟨⟨u,x⟩,h⟩⟩
  change f.app ((chooseEnd g ((g.comp f).comp s) (u.app 0)).app (t,x)) = f.app (g.app (t,x))
  unfold chooseEnd
  split
  · rfl
  exact app_eq e _

omit e in
theorem sides_start (g : Hom (cylinder B) X) {w : Hom (cylinder B) X}
    (a : evaluate w 0 = evaluate g i) (b : evaluate w 1 = ((evaluate g i).comp f).comp s) :
    evaluate (sides s f g) i = (incl (ends B)).comp w := by
  apply Hom.ext
  rintro p k ⟨⟨t,x⟩,j⟩
  change Const t at j
  have v : t.app 0 = 0 ∨ t.app 0 = 1 := (fun i : Fin 2 => show i = 0 ∨ i = 1 from by omega) _
  change (chooseEnd g ((g.comp f).comp s) (t.app 0)).app (atTime i k,x) = w.app (t,x)
  rcases v with v|v
  · rw [v,(constant j).trans (congrArg (fun l => atTime l k) v)]
    exact (app_eq a _).symm
  rw [v,(constant j).trans (congrArg (fun l => atTime l k) v)]
  exact (app_eq b _).symm

variable (h : FibreMap f)
include h

theorem travel (g : Hom (cylinder B) X) (i j : Fin 2) (a : Centred f s (evaluate g i)) :
    Centred f s (evaluate g j) := by
  obtain ⟨w,l,r,t⟩ := a
  let d : Data (cylinder B) f i := ⟨w,run f g,t⟩
  obtain ⟨v,⟨_,m⟩,b⟩ := d.lift h (S := ends B) (sides s f g)
    ⟨sides_start g l r,sides_over e g⟩
  refine ⟨evaluate v j,Hom.ext fun x => ?_,Hom.ext fun x => ?_,?_⟩
  · exact app_eq b (atTime j _,⟨(atTime 0 _,x),fun _ => rfl⟩)
  · exact app_eq b (atTime j _,⟨(atTime 1 _,x),fun _ => rfl⟩)
  exact congrArg (Hom.comp (atEnd j (cylinder B))) m

theorem centred_iff {a b : Hom B X} (w : Homotopic a b) : Centred f s a ↔ Centred f s b := by
  induction w with
  | edge v => exact ⟨travel e h v 0 1,travel e h v 1 0⟩
  | refl => exact Iff.rfl
  | symm _ t => exact t.symm
  | trans _ _ u v => exact u.trans v

theorem centred (a : Hom B X) (w : Homotopic a ((a.comp f).comp s)) : Centred f s a := by
  apply (centred_iff e h w).mpr
  refine ⟨(forget B).comp ((a.comp f).comp s),rfl,?_,rfl⟩
  exact Hom.ext fun x => (congrArg s.app (app_eq e (f.app (a.app x)))).symm

end
end WeakUnits.Rezk.Kan
