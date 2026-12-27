module
public import WeakUnits.EdgeRetraction
public import WeakUnits.LevelwiseInverses

@[expose] public section

/-! # A common trivial-fibration span for an equivalence of injectively fibrant diagrams -/

namespace WeakUnits.Rezk.Kan.GraphFactor
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z : Space.{1} n} {f : Hom X Y}

def first (X Y : Space.{1} n) : Hom (prod X Y) X := ⟨Prod.fst,fun _ _ _ => rfl⟩

def second (X Y : Space.{1} n) : Hom (prod X Y) Y := ⟨Prod.snd,fun _ _ _ => rfl⟩

def pair {Z : Space.{u} n} (f : Hom Z X) (g : Hom Z Y) : Hom Z (prod X Y) :=
  ⟨fun t => (f.app t,g.app t),fun b s t => Prod.ext (f.nat b s t) (g.nat b s t)⟩

theorem first_fibration (X : Space.{1} n) (k : Fibrant Y) : FibreMap (first X Y) := by
  intro t h u v e
  obtain ⟨a,b,_⟩ := k t h (u.comp (second X Y)) (endMap _) rfl
  exact ⟨pair v a,Hom.ext (fun x => Prod.ext (app_eq e x).symm (app_eq b x)),rfl⟩

theorem second_fibration (k : Fibrant X) (Y : Space.{1} n) : FibreMap (second X Y) := by
  intro t h u v e
  obtain ⟨a,b,_⟩ := k t h (u.comp (first X Y)) (endMap _) rfl
  exact ⟨pair a v,Hom.ext (fun x => Prod.ext (app_eq b x) (app_eq e x).symm),rfl⟩

theorem trivial (d : FibreMap f) (e : Invertible f) : Trivial f := by
  obtain ⟨s,l,r⟩ := e
  exact d.trivial s (fun b => l.pre b) r.symm

abbrev graph (f : Hom X Y) := pair (Hom.id X) f
abbrev middle (f : Hom X Y) := Tree.free Cylinder (graph f)
abbrev insert (f : Hom X Y) := Tree.up Cylinder (graph f)
abbrev left (f : Hom X Y) := (Tree.down Cylinder (graph f)).comp (first X Y)
abbrev right (f : Hom X Y) := (Tree.down Cylinder (graph f)).comp (second X Y)

theorem retract (f : Hom X Y) : (insert f).comp (left f) = Hom.id X := rfl
theorem factor (f : Hom X Y) : (insert f).comp (right f) = f := rfl

theorem projections (h : Fibrant X) (k : Fibrant Y) (d : Invertible f) :
    Trivial (left f) ∧ Trivial (right f) := by
  have r : FibreMap (Tree.down Cylinder (graph f)) := Tree.right _ _ _
  have p := MG.fibre_seq r (first_fibration X k)
  have q := MG.fibre_seq r (second_fibration h Y)
  have u : Invertible (insert f) := Anodyne.invertible (anodyne_up (graph f)) h (p.domain h)
  exact ⟨trivial p (u.cancel_left (Invertible.id _)),trivial q (u.cancel_left d)⟩

end
end WeakUnits.Rezk.Kan.GraphFactor
