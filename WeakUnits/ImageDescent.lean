module
public import WeakUnits.PositiveImage

@[expose] public section

/-! # Descent of simplices and of Kan lifting problems along an image factorization -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Range
variable (a : Mor P Q)

def Compatible (g : (P.maps R).obj n) : Prop :=
  ∀ {x m} (s t : (P.obj x).obj m) (u : Arrow m n), (a.val x).app s = (a.val x).app t →
    (g.val x).app (s,u) = (g.val x).app (t,u)

def choose (x : C.Obj) (t : ((image a).obj x).obj n) := (surjective a x n t).choose

theorem chosen (x : C.Obj) (t : ((image a).obj x).obj n) : (a.val x).app (choose a x t) = t.val :=
  congrArg Subtype.val (surjective a x n t).choose_spec

def descend (g : (P.maps R).obj n) (e : Compatible a g) : ((image a).maps R).obj n where
  val x :=
    { app := fun t => (g.val x).app (choose a x t.1,t.2)
      natural := by
        intro m k f t
        refine (e _ _ _ ?_).trans ((g.val x).natural f (choose a x t.1,t.2))
        exact (chosen a _ _).trans (((a.val x).natural f _).trans
          (congrArg ((Q.obj x).act f) (chosen a _ _))).symm }
  natural := by
    intro x y m f h t
    refine (e _ _ _ ?_).trans (g.natural f h (choose a y t.1,t.2))
    exact (chosen a _ _).trans ((a.natural f h _).trans
      (congrArg (Q.act f h).app (chosen a _ _))).symm

theorem descends (g : (P.maps R).obj n) (e : Compatible a g) :
    ((onto a).into R).app (descend a g e) = g :=
  Mor.ext fun x _ t => e _ _ _ (chosen a x (((onto a).val x).app t.1))

def lift (b : Map K (P.maps R)) (e : ∀ {n} (t : K.obj n), Compatible a (b.app t)) :
    Map K ((image a).maps R) where
  app t := descend a _ (e t)
  natural u t := injective a R _ <| (descends a _ (e _)).trans ((b.natural u t).trans
    ((((onto a).into R).natural u _).trans
      (congrArg ((P.maps R).act u) (descends a _ (e t)))).symm)

theorem fibration (k : Fibrant R) (p : Map L K) (m : Map L (Q.maps R))
    (z : KanFibration m) (b : Map K (P.maps R))
    (u : ∀ n, Function.Injective (@b.app n)) (e : ∀ {n} (t : K.obj n), Compatible a (b.app t))
    (w : p.thenMap b = m.thenMap (a.into R)) : KanFibration p := by
  apply KanFibration.remove (lift a b e)
  · intro n s t q
    exact u n ((descends a _ (e s)).symm.trans ((congrArg ((onto a).into R).app q).trans
      (descends a _ (e t))))
  have l : p.thenMap (lift a b e) = m.thenMap ((incl a).into R) := by
    apply Map.ext
    intro n t
    exact injective a R n ((descends a _ (e _)).trans (congrArg (fun j => Map.app j t) w))
  rw [l]
  intro X U V i h
  exact Bar.Diagram.NatMap.kan_seq z (k.maps_kan (mono a)) i h

end Range
end

end Positive
end WeakUnits.Theta
