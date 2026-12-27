module
public import WeakUnits.LargeCellShape

@[expose] public section

/-! # The free extension solves every specified small lifting problem -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z T : Space.{1} n}
variable {G : Test n → Prop} {f : Hom X Y}
namespace Tree
variable {i : Problem G Y}
variable {S : Part X} {a : Input f i}

def cell (h : Ready S a) : Hom i.space (stage G f S) :=
  ⟨fun t => ⟨_,h.plugged t⟩,fun b s t => Subtype.ext (h.toMatch.res b s t).symm⟩

def input (i : Problem G Y) (t : Hom i.face.obj (stage G f S)) : Input f i :=
  fun x => (t.app x).val

theorem ready (i : Problem G Y) (t : Hom i.face.obj (stage G f S))
    (e : t.comp (project G f S) = (incl i.face).comp i.target) : Ready S (input i t) :=
  ⟨⟨fun x => app_eq e x,fun b s x => congrArg Subtype.val (t.nat b s x).symm⟩,fun x => (t.app x).property⟩

theorem right (G : Test n → Prop) (f : Hom X Y) (S : Part X) : Right G (project G f S) := by
  intro t h a b e
  let i : Problem G Y := ⟨t,h,b⟩
  have u := ready i a e
  exact ⟨cell u,Hom.ext (fun x => Subtype.ext (inside (input i a) x)),Hom.ext (fun x => u.toMatch.base x)⟩

abbrev free (G : Test n → Prop) (f : Hom X Y) := stage G f (all X)
abbrev down (G : Test n → Prop) (f : Hom X Y) := project G f (all X)
def up (G : Test n → Prop) (f : Hom X Y) : Hom X (free G f) :=
  ⟨fun x => ⟨.seed x,.seed _ trivial⟩,fun _ _ _ => rfl⟩

theorem equation (G : Test n → Prop) (f : Hom X Y) : (up G f).comp (down G f) = f := rfl

end Tree

end
end WeakUnits.Rezk.Kan
