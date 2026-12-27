module
public import WeakUnits.LargeFibrantPowers

@[expose] public section

/-! # Functoriality of cellular replacement in the upper universe -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {G : Test n → Prop} {X Y Z : Space.{1} n}
namespace Tree

abbrev Raw (G : Test n → Prop) (X : Space.{1} n) := Tree G (endMap X)
abbrev fill (G : Test n → Prop) (X : Space.{1} n) := free G (endMap X)
abbrev insert (G : Test n → Prop) (X : Space.{1} n) := up G (endMap X)
variable (f : Hom X Y)

def rename : ∀ {p k}, Raw G X p k → Raw G Y p k
  | _, _, .seed x => .seed (f.app x)
  | _, _, .node i a t h => .node i (fun x => rename (a x)) t h

theorem rename_plug {i : Problem G (terminal n)} (a : Input (endMap X) i) (t : i.space.pt p k) :
    rename f (plug a t) = plug (fun x => rename f (a x)) t := by
  by_cases h : i.face.has t
  · exact (congrArg (rename f) (inside a ⟨t,h⟩)).trans
      (inside (fun u => rename f (a u)) ⟨t,h⟩).symm
  rw [outside a t h,outside _ t h,rename]

theorem rename_res (b : Op p q) (s : Delta k l) (t : Raw G X q l) :
    rename f (res b s t) = res b s (rename f t) := by
  cases t with
  | seed x => exact congrArg Tree.seed (f.nat b s x)
  | node i a t _ => exact rename_plug f a (i.space.res b s t)

theorem rename_good {t : Raw G X p k} (h : Good (all X) t) :
    Good (all Y) (rename f t) := by
  induction h with
  | seed => exact .seed _ trivial
  | @node _ _ i a _ e t l ih =>
    exact .node ih ⟨fun _ => rfl,fun b s x =>
      (rename_res f b s (a x)).symm.trans (congrArg (rename f) (e.natural b s x))⟩ t l

def map (G : Test n → Prop) (f : Hom X Y) : Hom (fill G X) (fill G Y) :=
  ⟨fun x => ⟨_,rename_good f x.property⟩,fun b s t => Subtype.ext (rename_res f b s t.val)⟩

theorem natural (G : Test n → Prop) (f : Hom X Y) :
    (insert G X).comp (map G f) = f.comp (insert G Y) := rfl

theorem rename_id (t : Raw G X p k) : rename (Hom.id X) t = t := by
  induction t with
  | seed => rfl
  | node i a t h ih =>
    have e : (fun {p k} (x : i.face.obj.pt p k) => rename (Hom.id X) (a x)) = @a :=
      funext fun _ => funext fun _ => funext fun x => ih x
    exact congrArg (fun b : Input (endMap X) i => node i b t h) e

theorem rename_comp (g : Hom Y Z) (t : Raw G X p k) :
    rename (f.comp g) t = rename g (rename f t) := by
  induction t with
  | seed => rfl
  | node i a t h ih =>
    have e : (fun {p k} (x : i.face.obj.pt p k) => rename (f.comp g) (a x)) =
        (fun {p k} (x : i.face.obj.pt p k) => rename g (rename f (a x))) :=
      funext fun _ => funext fun _ => funext fun x => ih x
    exact congrArg (fun b : Input (endMap Z) i => node i b t h) e

theorem map_id (G : Test n → Prop) (X : Space.{1} n) :
    map G (Hom.id X) = Hom.id _ := Hom.ext fun t => Subtype.ext (rename_id t.val)

theorem map_comp (G : Test n → Prop) (f : Hom X Y) (g : Hom Y Z) :
    map G (f.comp g) = (map G f).comp (map G g) :=
  Hom.ext fun t => Subtype.ext (rename_comp f g t.val)

end Tree

end
end WeakUnits.Rezk.Kan
