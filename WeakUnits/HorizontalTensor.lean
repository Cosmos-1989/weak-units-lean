module
public import WeakUnits.OrdinalOmissions

@[expose] public section

/-! # The representable tensor and evaluation at an outer degree -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {A : Space.{u} n} {B : Space.{v} n} {X : Space.{w} (n+1)} {Y : Space.{z} (n+1)}
    {f : Hom X Y}

def level (f : Hom X Y) (m : Nat) : Hom (layer X m) (layer Y m) :=
  ⟨fun x => f.app x,fun b s x => f.nat (join (Delta.ident m) b) s x⟩

def act (X : Space.{w} (n+1)) (u : Delta a b) : Hom (layer X b) (layer X a) :=
  ⟨fun x => eval X u x,by
    intro p q k l m s x
    refine (X.comp (join u (Op.ident p)) (join (Delta.ident b) m) (Delta.ident k) s x).trans ?_
    refine Eq.trans ?_ (X.comp (join (Delta.ident a) m) (join u (Op.ident q)) s (Delta.ident l) x).symm
    exact congrArg (fun v => X.res (join u v) s x) ((Op.id_comp m).trans (Op.comp_id m).symm)⟩

theorem act_comp (X : Space.{w} (n+1)) (u : Delta a b) (v : Delta b c)
    (x : (layer X c).pt p k) :
    (act X u).app ((act X v).app x) = (act X (u.comp v)).app x := by
  refine (X.comp (join u (Op.ident p)) (join v (Op.ident p)) (Delta.ident k) (Delta.ident k) x).trans ?_
  exact congrArg (fun m => X.res (join (u.comp v) m) (Delta.ident k) x) (Op.id_comp _)

theorem act_id (x : (layer X m).pt p k) :
    (act X (Delta.ident m)).app x = x := X.ident x

def realize (g : Hom A (layer X m)) : Hom (tensor m A) X where
  app x := (act X x.1).app (g.app x.2)
  nat := by
    intro p q k l b s x
    refine (congrArg (act X (b.1.comp x.1)).app (g.nat b.2 s x.2)).trans ?_
    refine (X.comp (join (b.1.comp x.1) (Op.ident p.2))
      (join (Delta.ident m) b.2) (Delta.ident k) s _).trans ?_
    refine Eq.trans ?_ (X.comp b (join x.1 (Op.ident q.2)) s (Delta.ident l) _).symm
    exact congrArg (fun v => X.res (join (b.1.comp x.1) v) s (g.app x.2))
      ((Op.id_comp b.2).trans (Op.comp_id b.2).symm)

def sample (g : Hom (tensor m A) X) : Hom A (layer X m) where
  app x := g.app (Delta.ident m,x)
  nat b s x := g.nat (join (Delta.ident m) b) s (Delta.ident m,x)

theorem sampled (g : Hom A (layer X m)) : sample (realize g) = g :=
  Hom.ext fun _ => act_id _

theorem realized (g : Hom (tensor m A) X) : realize (sample g) = g := by
  apply Hom.ext
  intro p k x
  exact (g.nat (join x.1 (Op.ident p.2)) (Delta.ident k) (Delta.ident m,x.2)).symm.trans
    (congrArg g.app (Prod.ext rfl (A.ident _)))

def boundary (m : Nat) (A : Space.{u} n) : Part (tensor m A) where
  has x := ¬ Onto x.1
  stable b _ _ d h := d (Onto.pre b.1 h)

def frame (m : Nat) (U : Part A) : Part (tensor m A) where
  has x := (¬ Onto x.1) ∨ U.has x.2
  stable b s _ h := h.imp (fun d j => d (Onto.pre b.1 j)) (U.stable b.2 s)

end Rows

end
end WeakUnits.Rezk.Kan
