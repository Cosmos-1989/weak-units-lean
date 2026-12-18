module
public import WeakUnits.ParameterizedSpine

@[expose] public section

/-! # Composition triangles with prescribed constant endpoints -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

abbrev Room (X : Pre (wreath C)) (x : C.Obj) (a b : (ob X).obj 0) := (hom X a b).obj x

def raw (f : Map K (Room X x a b)) := f.thenMap (atPair X a b x).incl

theorem raw_ext {f g : Map K (Room X x a b)} (h : raw f = raw g) : f = g :=
  Pasting.Map.ext fun t => Subtype.ext (congrArg (fun v => Pasting.Map.app v t) h)

def Form (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) (r : Map K (Room X x a c)) :=
  Triangle (family X K) x (raw f) (raw g) (raw r)

variable {f : Map K (Room X x a b)} {g : Map K (Room X x b c)} {r : Map K (Room X x a c)}

theorem applied {D E : Simp} {s t : Map D E} (h : s = t) (z : D.obj n) :
    s.app z = t.app z := congrArg (fun v => Pasting.Map.app v z) h

theorem meet (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :
    dst (family X K) (x := x) (raw f) = src (family X K) (raw g) :=
  Pasting.Map.ext fun t => (f.app t).property.2.trans (g.app t).property.1.symm

theorem first (x : C.Obj) (s : (X.obj (rep x 2)).obj n) :
    (srcMap X x).app ((X.act (leg x .out)).app s) =
      (srcMap X x).app ((X.act (leg x .fst)).app s) :=
  by
    refine (X.comp _ _ s).trans (Eq.trans ?_ (X.comp _ _ s).symm)
    exact congrArg (fun u => (X.act u).app s) (point_one rfl)

theorem last (x : C.Obj) (s : (X.obj (rep x 2)).obj n) :
    (dstMap X x).app ((X.act (leg x .out)).app s) =
      (dstMap X x).app ((X.act (leg x .snd)).app s) :=
  by
    refine (X.comp _ _ s).trans (Eq.trans ?_ (X.comp _ _ s).symm)
    exact congrArg (fun u => (X.act u).app s) (point_one rfl)

def close (v : Map K (X.obj (rep x 2)))
    (l : v.thenMap (X.act (leg x .fst)) = raw f) (u : v.thenMap (X.act (leg x .snd)) = raw g) :
    Map K (Room X x a c) where
  app t := ⟨(X.act (leg x .out)).app (v.app t),
    (first (X := X) x _).trans ((congrArg (srcMap X x).app (applied l t)).trans (f.app t).property.1),
    (last (X := X) x _).trans ((congrArg (dstMap X x).app (applied u t)).trans (g.app t).property.2)⟩
  natural w t := Subtype.ext ((v.thenMap (X.act (leg x .out))).natural w t)

theorem exists_form (h : (ground X).Good S.wreathSystem)
    (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :
    ∃ r, Form f g r := by
  obtain ⟨v,z⟩ := assemble h (double (K := family X K) (x := x) (meet f g))
  have l : v.thenMap (X.act (leg x .fst)) = raw f := z (0 : Fin 2)
  have u : v.thenMap (X.act (leg x .snd)) = raw g := z (1 : Fin 2)
  exact ⟨close v l u,v,l,u,rfl⟩

theorem Form.pre (h : Form f g r) (q : Map L K) :
    Form (q.thenMap f) (q.thenMap g) (q.thenMap r) := by
  obtain ⟨v,l,u,z⟩ := h
  exact ⟨q.thenMap v,congrArg (fun w : Map K (X.obj (susp x)) => q.thenMap w) l,
    congrArg (fun w => q.thenMap w) u,congrArg (fun w => q.thenMap w) z⟩

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
