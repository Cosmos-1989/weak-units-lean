module
public import WeakUnits.StrictNerve

@[expose] public section

/-! # Strict functors between presheaf-enriched categories -/
namespace WeakUnits.Interval.Enriched
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath
variable {C : Cat} {A B D : Enriched C} {x y z : C.Obj} {X Y : Shape C} {m n : Nat}

structure Functor (A B : Enriched C) where
  obj : A.Obj → B.Obj
  hom : NatMap A.hom B.hom
  src : ∀ {x} (t : A.hom.obj x), B.src (hom.app t) = obj (A.src t)
  dst : ∀ {x} (t : A.hom.obj x), B.dst (hom.app t) = obj (A.dst t)
  unit : ∀ {x} (t : A.Obj), hom.app (A.unit (x := x) t) = B.unit (obj t)
  mul : ∀ {x} {a b : A.hom.obj x}, A.dst a = A.src b →
    hom.app (A.mul a b) = B.mul (hom.app a) (hom.app b)

namespace Functor
variable (F : Functor A B)

def id (A : Enriched C) : Functor A A :=
  ⟨_root_.id,⟨_root_.id,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def seq (G : Functor B D) : Functor A D where
  obj x := G.obj (F.obj x)
  hom := F.hom.seq G.hom
  src t := (G.src _).trans (congrArg _ (F.src t))
  dst t := (G.dst _).trans (congrArg _ (F.dst t))
  unit t := (congrArg G.hom.app (F.unit t)).trans (G.unit _)
  mul h := (congrArg G.hom.app (F.mul h)).trans
    (G.mul ((F.dst _).trans ((congrArg _ h).trans (F.src _).symm)))

theorem ext {F G : Functor A B} (o : ∀ t, F.obj t = G.obj t)
    (h : ∀ {x} (t : A.hom.obj x), F.hom.app t = G.hom.app t) : F = G := by
  have p := NatMap.ext (p := F.hom) (q := G.hom) h
  cases F; cases G
  cases funext o
  cases p
  rfl

def panel (p : A.Panel X) : B.Panel X where
  obj i hi := F.obj (p.obj i hi)
  col i := F.hom.app (p.col i)
  src i := (F.src _).trans (congrArg F.obj (p.src i))
  dst i := (F.dst _).trans (congrArg F.obj (p.dst i))

theorem along (p : A.Panel X) (u : Pick x X) (i j h k) :
    F.hom.app ((p.along u).part i j h k) = ((F.panel p).along u).part i j h k := by
  induction h with
  | refl =>
    rw [Chain.vertices,Chain.vertices,Panel.vertex,Panel.vertex]
    exact F.unit _
  | @step j h ih =>
    have a := (p.along u).join i j _ h (Nat.le_succ j) k
    have b := ((F.panel p).along u).join i j _ h (Nat.le_succ j) k
    rw [← a.2,← b.2]
    change F.hom.app (A.mul _ ((p.along u).edge ⟨j,k⟩)) =
      B.mul _ (((F.panel p).along u).edge ⟨j,k⟩)
    exact (F.mul a.1).trans (both B.mul (ih _) ((congrArg F.hom.app (p.edge u ⟨j,k⟩)).trans
      ((F.hom.natural (u _) _).trans ((F.panel p).edge u ⟨j,k⟩).symm)))

theorem natural (f : Theta.Hom X Y) (p : A.Panel Y) :
    F.panel (p.res f) = (F.panel p).res f := by
  refine Panel.ext (fun _ _ => rfl) ?_
  intro i
  exact (F.along p (A.pick f i) _ _ _ _).trans
    ((F.panel p).along_eq (fun j a b =>
      (A.picked f (i := i) ⟨a,b⟩).trans (B.picked f ⟨a,b⟩).symm))

noncomputable def nerve : NatMap A.nerve B.nerve :=
  ⟨F.panel,F.natural⟩

theorem faithful {F G : Functor A B} (k : F.nerve = G.nerve) : F = G := by
  apply ext
  · intro t
    exact congrArg (fun v : NatMap A.nerve B.nerve => objectAt B (v.app (objectPanel A t))) k
  intro x t
  exact congrArg (fun v : NatMap A.nerve B.nerve => arrowAt B (v.app (arrowPanel A t))) k

end Functor
end WeakUnits.Interval.Enriched
