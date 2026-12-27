module
public import WeakUnits.LayerwiseBridge
public import WeakUnits.SegalPresentation

@[expose] public section

/-! # Identifying an auxiliary string direction with either simplicial variable -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
variable {T : Space.{u} 2} {U : Space.{v} 2} {Z : Space.{w} 1} {W : Space.{z} 1}

inductive Axis
  | hor
  | ver
open Axis

def width (d : Axis) (p : Shape 1) (m : Nat) : Nat := match d with
  | hor => p.1
  | ver => m

def pick (d : Axis) (i : Op p q) (s : Delta k l) : Delta (width d p k) (width d q l) :=
  match d with
  | hor => i.1
  | ver => s

theorem pick_id (d : Axis) (p k) :
    pick d (Op.ident p) (Delta.ident k) = Delta.ident _ := by cases d <;> rfl

theorem pick_comp (d : Axis) (i : Op p q) (j : Op q r) (s : Delta k l) (t : Delta l m) :
    pick d (Op.comp i j) (s.comp t) = (pick d i s).comp (pick d j t) := by cases d <;> rfl

def block (d : Axis) (n : Nat) : Space.{0} 1 where
  pt p k := Delta (width d p k) n
  res i s x := (pick d i s).comp x
  ident x := by rw [pick_id]; rfl
  comp i j s t x := by rw [pick_comp]; rfl

def step (d : Axis) (e : Delta a b) : Hom (block d a) (block d b) :=
  ⟨fun x => x.comp e,fun _ _ _ => rfl⟩

def face (d : Axis) (T : Space.{u} 2) : Space.{u} 1 where
  pt p k := T.pt (cons (width d p k) p) k
  res i s x := T.res (join (pick d i s) i) s x
  ident x := by rw [pick_id]; exact T.ident _
  comp i j s t x := by rw [pick_comp]; exact T.comp _ _ _ _ _

def faceMap (d : Axis) (f : Hom T U) : Hom (face d T) (face d U) :=
  ⟨fun x => f.app x,fun i s x => f.nat (join (pick d i s) i) s x⟩

def facePart (d : Axis) (V : Part T) : Part (face d T) where
  has x := V.has x
  stable i s _ h := V.stable (join (pick d i s) i) s h

def resolution (d : Axis) (Z : Space.{w} 1) : Space.{w} 2 where
  pt p k := (power (block d p.1) Z).pt p.2 k
  res i s h := (prodMap (step d i.1) (move i.2 s)).comp h
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def extend (d : Axis) (f : Hom (face d T) Z) : Hom T (resolution d Z) where
  app x := {
    app := fun y => f.app (T.res (join y.1 y.2.1) y.2.2 x)
    nat := fun i s y =>
      (congrArg f.app (T.comp (join (pick d i s) i) (join y.1 y.2.1) s y.2.2 x).symm).trans
        (f.nat i s _) }
  nat i s x := Hom.ext fun y => congrArg f.app (T.comp (join y.1 y.2.1) i y.2.2 s x)

def reduce (d : Axis) (g : Hom T (resolution d Z)) : Hom (face d T) Z where
  app {p k} x := (g.app x).app (Delta.ident _,Op.ident p,Delta.ident k)
  nat := by
    intro p q k l i s x
    exact (congrArg (fun u : (resolution d Z).pt (cons (width d p k) p) k =>
      u.app (Delta.ident _,Op.ident p,Delta.ident k)) (g.nat (join (pick d i s) i) s x)).trans
        ((g.app x).nat i s (Delta.ident _,Op.ident q,Delta.ident l))

theorem reduce_extend (d : Axis) (f : Hom (face d T) Z) : reduce d (extend d f) = f :=
  Hom.ext fun x => congrArg f.app (T.ident x)

theorem extend_reduce (d : Axis) (g : Hom T (resolution d Z)) : extend d (reduce d g) = g := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  exact congrArg (fun u : (resolution d Z).pt (cons (width d q l) q) l =>
    u.app (Delta.ident _,Op.ident q,Delta.ident l)) (g.nat (join y.1 y.2.1) y.2.2 x)

theorem fibrant (d : Axis) (k : Fibrant Z) : Fibrant (resolution d Z) := by
  rintro _ ⟨B,U,i,rfl⟩ g t _
  obtain ⟨v,h⟩ := k.tube (facePart d U) i (reduce d g)
  refine ⟨extend d (T := cylinder B) v,?_,Hom.ext fun _ => rfl⟩
  refine Eq.trans ?_ (extend_reduce d g)
  apply Hom.ext
  intro p m x
  apply Hom.ext
  intro q l y
  exact app_eq h ((tube U i).obj.res (join y.1 y.2.1) y.2.2 x)

def fixed (Z : Space.{w} 1) : Space.{w} 2 where
  pt p k := Z.pt p.2 k
  res i s x := Z.res i.2 s x
  ident _ := Z.ident _
  comp _ _ _ _ _ := Z.comp _ _ _ _ _

def insert (d : Axis) (Z : Space.{w} 1) : Hom (fixed Z) (resolution d Z) :=
  extend d (T := fixed Z) (Hom.id Z)

theorem mono (d : Axis) (Z : Space.{w} 1) : Mono (insert d Z) := by
  intro p k x y h
  have e := app_eq h ((Delta.drop _).comp (Delta.point 0),Op.ident p.2,Delta.ident k)
  exact (Z.ident x).symm.trans (e.trans (Z.ident y))

end MG

end
end WeakUnits.Rezk.Kan
