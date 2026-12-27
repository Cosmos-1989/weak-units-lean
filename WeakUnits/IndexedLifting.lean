module
public import WeakUnits.IndexedCompatibility

@[expose] public section

/-! # An objectwise criterion for lifting a specified natural square -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

open Bar.Bifunctor

variable (i : SourceMap L M) (u : Pasting.Below U V)
  (top : Family M T U) (base : Family L T V)

def square (e : top.pre i = base.sub u) : Square (restrict i T) u where
  top := top.coherent
  base := base.coherent
  comm p t k := Site.NatMap.ext fun s =>
    congrArg ((T.res p.long).val _).app
      (congrArg (fun f : Family L T U => ((f.val p.last).val t k).app s) e)

def Local : Prop :=
  ∀ {a b} (j : J.Hom a b) (n : Nat), Square.Extends (along (i.val b) (T.obj a)) u n
    (top.constant j n) (base.constant j n)

/-- Only the two prescribed maps occur in the local problems. -/
theorem lift_split (h : T.Splitting) (e : top.pre i = base.sub u) (k : Local i u top base) :
    ∃ d : Family M T V, d.sub u = top ∧ d.pre i = base := by
  have d (n) (p : Bar.String J n) : Square.Extends ((restrict i T).on p) u n
      (Square.provided top.coherent p) (Square.provided base.coherent p) := by
    rw [Family.provided,Family.provided]
    exact k p.long n
  obtain ⟨q,r,s⟩ := (square i u top base e).specified (fun p => d _ p)
  let l := h
  refine ⟨(Family.rectify q).post l.map,?_,?_⟩
  · exact (congrArg (fun z => Family.post z l.map)
      (Family.rectify_sub top.coherent u (s := q) r)).trans (top.unresolve l)
  exact (congrArg (fun z => Family.post z l.map)
    (Family.rectify_pre q i (s := base.coherent) s)).trans (base.unresolve l)

theorem lift (h : Injective T) (e : top.pre i = base.sub u) (k : Local i u top base) :
    ∃ d : Family M T V, d.sub u = top ∧ d.pre i = base := by
  exact lift_split i u top base (Classical.choice (Target.splits h)) e k

end WeakUnits.Theta.Indexed
