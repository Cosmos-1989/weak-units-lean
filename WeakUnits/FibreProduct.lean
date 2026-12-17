module
public import WeakUnits.OverEquivalence

@[expose] public section

/-! # Families of hom objects with prescribed and possibly overlapping boundaries -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B R : Simp}

namespace Over
variable {P Q T D : Over Z} {a : Hom P Q} {b : Hom Q T}

namespace Fields

variable {I : Type} {F G H : I → Over Z} (r : I → Map X Z)

structure Record (F : I → Over Z) (n : Nat) where
  key : X.obj n
  item : ∀ i, ((F i).space.obj n)
  fits : ∀ i, (F i).proj.app (item i) = (r i).app key

variable {r}
theorem Record.ext {d e : Record r F n} (h : d.key = e.key)
    (k : ∀ i, d.item i = e.item i) : d = e := by
  cases d
  cases e
  cases h
  cases funext k
  rfl

variable (r)

def product (F : I → Over Z) : Over X where
  space :=
    { obj := Record r F
      act := fun u p => ⟨X.act u p.key,fun i => (F i).space.act u (p.item i),
        fun i => ((F i).proj.natural u _).trans
          ((congrArg (Z.act u) (p.fits i)).trans ((r i).natural u _).symm)⟩
      ident := fun p => Record.ext (X.ident _) fun i => (F i).space.ident (p.item i)
      comp := fun u v p => Record.ext (X.comp u v _) fun i => (F i).space.comp u v (p.item i) }
  proj := ⟨fun p => p.key,fun _ _ => rfl⟩

def map (f : ∀ i, Hom (F i) (G i)) : Hom (product r F) (product r G) where
  map :=
    { app := fun p => ⟨p.key,fun i => (f i).map.app (p.item i),fun i => ((f i).base _).trans (p.fits i)⟩
      natural := fun u p => Record.ext rfl (fun i => (f i).map.natural u (p.item i)) }
  base _ := rfl

def path {f g : ∀ i, Hom (F i) (G i)} (p : ∀ i, Path (f i) (g i)) :
    Path (map r f) (map r g) where
  run t u := ⟨t.key,fun i => (p i).run (t.item i) u,
    fun i => ((p i).fixed _ _).trans (t.fits i)⟩
  natural u t v := Record.ext rfl fun i => (p i).natural u (t.item i) v
  start _ := Record.ext rfl fun i => (p i).start _
  finish _ := Record.ext rfl fun i => (p i).finish _
  fixed _ _ := rfl

theorem trivial {f : ∀ i, Hom (F i) (G i)} (k : ∀ i, TrivialFibration (f i).map) :
    TrivialFibration (map r f).map := by
  intro A U V u c d h
  let x (i) : PartialMap U (F i).space :=
    ⟨fun t l => (c.val t l).item i,fun v t l => congrArg (fun z => Record.item z i) (c.natural v t l)⟩
  let y (i) : PartialMap V (G i).space :=
    ⟨fun t l => (d.val t l).item i,fun v t l => congrArg (fun z => Record.item z i) (d.natural v t l)⟩
  have lift (i) := k i u (x i) (y i) (PartialMap.ext fun t l =>
    congrArg (fun z => Record.item z i) (val_eq h t l))
  refine ⟨⟨fun t l => ⟨(d.val t l).key,fun i => (lift i).choose.val t l,?_⟩,
    fun v t l => Record.ext (congrArg (Record.key (F := G)) (d.natural v t l))
      (fun i => (lift i).choose.natural v t l)⟩,
    PartialMap.ext fun t l => Record.ext (congrArg (Record.key (F := G)) (val_eq h t l)).symm
      (fun i => val_eq (lift i).choose_spec.1 t l),
    PartialMap.ext fun t l => Record.ext rfl (fun i => val_eq (lift i).choose_spec.2 t l)⟩
  intro i
  exact ((f i).base _).symm.trans ((congrArg (G i).proj.app (val_eq (lift i).choose_spec.2 t l)).trans
    ((d.val t l).fits i))

end Fields
end Over
end WeakUnits.Pasting
