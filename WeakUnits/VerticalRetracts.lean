module
public import WeakUnits.LayeredExtension

@[expose] public section

/-! # Transport of lifting properties across retractions in different universes -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}
variable {D : Space.{z} n}

theorem retract_trivial {a : Hom X Y} {b : Hom B D}
    (i : Hom X B) (j : Hom Y D) (s : Hom B X) (t : Hom D Y)
    (e : i.comp b = a.comp j) (r : s.comp a = b.comp t)
    (l : i.comp s = Hom.id X) (q : j.comp t = Hom.id Y)
    (h : Trivial b) : Trivial a := by
  intro V _ f g w
  obtain ⟨v,u,k⟩ := h V trivial (f.comp i) (g.comp j)
    ((congrArg (Hom.comp f) e).trans (congrArg (fun x => Hom.comp x j) w))
  exact ⟨v.comp s,(congrArg (fun x => Hom.comp x s) u).trans (congrArg (Hom.comp f) l),
    (congrArg (Hom.comp v) r).trans ((congrArg (fun x => Hom.comp x t) k).trans
      (congrArg (Hom.comp g) q))⟩

theorem retract_restriction (i : Hom X Y) (s : Hom Y X) (l : i.comp s = Hom.id X)
    (f : Hom B D) (h : Trivial (Kan.restrict f Y)) : Trivial (Kan.restrict f X) :=
  retract_trivial (zeroMap (post D i)) (zeroMap (post B i))
    (zeroMap (post D s)) (zeroMap (post B s)) rfl rfl
    (congrArg (fun v => zeroMap (post D v)) l)
    (congrArg (fun v => zeroMap (post B v)) l) h

theorem retract_fibrant (i : Hom X Y) (s : Hom Y X) (l : i.comp s = Hom.id X)
    (h : Fibrant Y) : Fibrant X := by
  rintro _ ⟨A,V,t,rfl⟩ a b _
  obtain ⟨v,e⟩ := h.tube V t (a.comp i)
  exact ⟨v.comp s,(congrArg (fun x => Hom.comp x s) e).trans
    (congrArg (Hom.comp a) l),Hom.ext fun _ => rfl⟩

theorem retract_complete {A : Space.{u} 1} {B : Space.{v} 1}
    (i : Hom A B) (s : Hom B A) (l : i.comp s = Hom.id A) (h : Complete B) : Complete A :=
  ⟨retract_fibrant i s l h.1,fun m => retract_restriction i s l _ (h.2.1 m),
    retract_restriction i s l _ h.2.2⟩

theorem Complete.up {A : Space.{0} 1} (h : Complete A) : CSS.Complete (TupleFrame.enlarge A) :=
  (large _).mpr (retract_complete (TupleFrame.leave A) (TupleFrame.enter A) rfl h)

end
end WeakUnits.Rezk.Kan.Basis
