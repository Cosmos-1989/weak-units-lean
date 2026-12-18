module
public import WeakUnits.ParameterizedTriangle

@[expose] public section

/-! # Contractible choices of products for simplicial families -/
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

variable {f f' : Map K (Room X x a b)} {g g' : Map K (Room X x b c)} {r r' : Map K (Room X x a c)}

abbrev Section (X : Pre (wreath C)) (x : C.Obj) :=
  Pasting.Contraction ((ground X).spine (rep x 2)).map

variable (s : Section X x)

def pair (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :=
  spans (double (K := family X K) (x := x) (meet f g))

def shape (s : Section X x) (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :=
  (pair f g).thenMap s.sectionMap

theorem onLeft (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :
    (shape s f g).thenMap (X.act (leg x .fst)) = raw f :=
  Pasting.Map.ext fun t => congrArg (fun u : (spineAt (ground X) x).obj _ => u.item (0 : Fin 2))
    (s.right ((pair f g).app t))

theorem onRight (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :
    (shape s f g).thenMap (X.act (leg x .snd)) = raw g :=
  Pasting.Map.ext fun t => congrArg (fun u : (spineAt (ground X) x).obj _ => u.item (1 : Fin 2))
    (s.right ((pair f g).app t))

def mul (s : Section X x) (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :=
  close (shape s f g) (onLeft s f g) (onRight s f g)

theorem triangle_mul (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) :
    Form f g (mul s f g) :=
  ⟨shape s f g,onLeft s f g,onRight s f g,rfl⟩

theorem mul_pre (f : Map K (Room X x a b)) (g : Map K (Room X x b c)) (q : Map L K) :
    mul s (q.thenMap f) (q.thenMap g) = q.thenMap (mul s f g) := by
  apply Pasting.Map.ext
  intro n t
  have e : (pair (q.thenMap f) (q.thenMap g)).app t = (pair f g).app (q.app t) :=
    spine_ext rfl rfl
  exact Subtype.ext (congrArg (X.act (leg x .out)).app (congrArg s.sectionMap.app e))

theorem Form.result (h : Form f g r) : Homotopic (mul s f g) r := by
  obtain ⟨v,l,u,z⟩ := h
  let w : Map (Pasting.Track.slab K) (X.obj (rep x 2)) :=
    ⟨fun y => s.run (v.app y.1) y.2,fun i y =>
      (congrArg (fun j => s.run j (i.comp y.2)) (v.natural i y.1)).trans
        (s.natural i (v.app y.1) y.2)⟩
  let π : Map (Pasting.Track.slab K) K := ⟨Prod.fst,fun _ _ => rfl⟩
  have b : w.thenMap (X.act (leg x .fst)) = raw (π.thenMap f) :=
    Pasting.Map.ext fun y => (congrArg (fun t : (spineAt (ground X) x).obj _ => t.item (0 : Fin 2))
      (s.over (v.app y.1) y.2)).trans (applied l y.1)
  have q : w.thenMap (X.act (leg x .snd)) = raw (π.thenMap g) :=
    Pasting.Map.ext fun y => (congrArg (fun t : (spineAt (ground X) x).obj _ => t.item (1 : Fin 2))
      (s.over (v.app y.1) y.2)).trans (applied u y.1)
  let H := close w b q
  refine .step ⟨fun y i => H.app (y,i),fun u y i => H.natural u (y,i),?_,?_⟩
  · intro n y
    have eq : ((ground X).spine (rep x 2)).map.app (v.app y) = (pair f g).app y :=
      spine_ext (applied l y) (applied u y)
    exact Subtype.ext (congrArg (X.act (leg x .out)).app
      ((s.start (v.app y)).trans (congrArg s.sectionMap.app eq)))
  intro n y
  exact Subtype.ext ((congrArg (X.act (leg x .out)).app (s.finish (v.app y))).trans (applied z y))

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
