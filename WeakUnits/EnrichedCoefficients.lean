module
public import WeakUnits.IndexedTarget
public import WeakUnits.EndLifting
public import WeakUnits.EnrichedYoneda

@[expose] public section

/-! # The homotopy end of mapping objects between diagrams of simplicial presheaves -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow TrivialFibration HEquiv)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N T R S : Target J C}
namespace Enriched

def pair (M T : Target J C) : Bifunctor J where
  obj a b := (M.obj b).maps (T.obj a)
  res i j := (((M.res j).into _).thenMap ((T.res i).out _))
  unit t := Transform.ext fun _ _ s =>
    (T.one _).trans (congrArg (t.val _).app (Prod.ext (M.one s.1) rfl))
  comp := by
    intro a b x y d e n u v i j t
    apply Transform.ext
    intro l m s
    exact (T.mul u i _).trans (congrArg ((T.res (J.mul u i)).val l).app
      (congrArg (t.val l).app (Prod.ext (M.mul j v s.1) rfl)))

def restrict (i : Change L M) (T : Target J C) : (pair M T).NatMap (pair L T) where
  val a b := (i.val b).into (T.obj a)
  natural f g t := Transform.ext fun _ _ s =>
    congrArg ((T.res f).val _).app
      (congrArg (t.val _).app (Prod.ext (i.natural g s.1).symm rfl))

def coherent (d : Change M T) : (pair M T).hoend.obj 0 where
  val p _ _ :=
    { val := fun x => ⟨fun t => ((T.res p.long).val x).app (((d.val p.last).val x).app t.1),
        fun u t => (congrArg ((T.res p.long).val x).app
          (((d.val p.last).val x).natural u t.1)).trans (((T.res p.long).val x).natural u _)⟩
      natural := fun f t => (congrArg ((T.res p.long).val _).app
        ((d.val p.last).natural f t.1)).trans ((T.res p.long).natural f _) }
  natural := by
    intro m n u p t h
    symm
    apply Transform.ext
    intro x k s
    let z := ((d.val p.last).val x).app s.1
    refine (congrArg ((T.res (p.front u)).val x).app
      (congrArg ((T.res (p.res u).long).val x).app (d.natural (p.rear u) s.1))).trans ?_
    exact (congrArg ((T.res (p.front u)).val x).app (T.mul _ _ z)).trans
      ((T.mul _ _ z).trans (congrArg (fun i => ((T.res i).val x).app z) (p.cut u)))

def thenMap (d : Change L M) (e : Change M T) : Change L T where
  val a := (d.val a).thenMap (e.val a)
  natural i t := (congrArg ((e.val _).val _).app (d.natural i t)).trans (e.natural i _)

theorem coherent_pre (i : Change L M) (d : Change M T) :
    (restrict i T).induce.app (coherent d) = coherent (thenMap i d) := rfl

end Enriched
end
end WeakUnits.Theta.Indexed
