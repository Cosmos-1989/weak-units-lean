module
public import WeakUnits.LargeCellTrees

@[expose] public section

/-! # Face operators and subcomplexes of the large cellular construction -/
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

structure Ready (S : Part X) (a : Input f i) : Prop extends Match a where
  sub : ∀ {q l} (u : i.face.obj.pt q l), Good S (a u)

theorem Match.base (g : Match a) (t : i.space.pt p k) :
    (plug a t).base = i.target.app t := by
  by_cases h : i.face.has t
  · exact (congrArg Tree.base (inside a ⟨t,h⟩)).trans (g.target _)
  rw [outside a t h]
  rfl

theorem Match.res (g : Match a) (b : Op p q) (s : Delta k l) (t : i.space.pt q l) :
    (plug a t).res b s = plug a (i.space.res b s t) := by
  by_cases h : i.face.has t
  · exact (congrArg (Tree.res b s) (inside a ⟨t,h⟩)).trans
      ((g.natural b s _).trans (inside a (i.face.obj.res b s ⟨t,h⟩)).symm)
  rw [outside a t h]
  rfl

theorem Ready.plugged (g : Ready S a) (t : i.space.pt p k) : Good S (plug a t) := by
  by_cases h : i.face.has t
  · exact (inside a ⟨t,h⟩).symm ▸ g.sub ⟨t,h⟩
  rw [outside a t h]
  exact .node g.sub g.toMatch _ _

theorem Good.face {t : Tree G f q l} (g : Good S t) (b : Op p q) (s : Delta k l) :
    Good S (t.res b s) := by
  cases g with
  | seed x h => exact .seed _ (S.stable b s h)
  | node h e _ _ => exact Ready.plugged ⟨e,h⟩ _

theorem Good.weaken {U : Part X} (d : ∀ {p k} (x : X.pt p k), S.has x → U.has x)
    {t : Tree G f p k} (g : Good S t) : Good U t := by
  induction g with
  | seed x h => exact .seed x (d x h)
  | node _ e t h ih => exact .node ih e t h

theorem Good.over {t : Tree G f q l} (g : Good S t) (b : Op p q) (s : Delta k l) :
    (t.res b s).base = Y.res b s t.base := by
  cases g with
  | seed => exact f.nat b s _
  | @node _ _ i _ _ e t _ => exact (e.base _).trans (i.target.nat b s t)

def stage (G : Test n → Prop) (f : Hom X Y) (S : Part X) : Space.{1} n where
  pt p k := {t : Tree G f p k // Good S t}
  res b s t := ⟨_,t.property.face b s⟩
  ident := by
    rintro p k ⟨t,g⟩
    apply Subtype.ext
    cases g with
    | seed x _ => exact congrArg Tree.seed (X.ident x)
    | @node _ _ i a _ _ t h => exact (congrArg (plug a) (i.space.ident t)).trans (outside a t h)
  comp := by
    rintro p q r k l m b c s u ⟨t,g⟩
    apply Subtype.ext
    cases g with
    | seed x _ => exact congrArg Tree.seed (X.comp b c s u x)
    | @node _ _ i a _ e t _ => exact (e.res b s _).trans (congrArg (plug a) (i.space.comp b c s u t))

def project (G : Test n → Prop) (f : Hom X Y) (S : Part X) : Hom (stage G f S) Y :=
  ⟨fun t => t.val.base, fun b s t => t.property.over b s⟩

def unit (G : Test n → Prop) (f : Hom X Y) (S : Part X) : Hom S.obj (stage G f S) :=
  ⟨fun t => ⟨.seed t.val,.seed _ t.property⟩,fun _ _ _ => rfl⟩

def includeAll (G : Test n → Prop) (f : Hom X Y) (S : Part X) :
    Hom (stage G f S) (stage G f (all X)) :=
  ⟨fun t => ⟨t.val,t.property.weaken (fun _ _ => trivial)⟩,fun _ _ _ => rfl⟩

end Tree

end
end WeakUnits.Rezk.Kan
