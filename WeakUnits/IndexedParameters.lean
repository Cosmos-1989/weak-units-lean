module
public import WeakUnits.IndexedMapping
public import WeakUnits.EnrichedMapping

@[expose] public section

/-! # The strict simplicial natural transformation space represents all parameter diagrams -/

namespace WeakUnits.Theta.Indexed.Parameters
open Site Ordinary
open Pasting (Map Simp)
variable {J : Category.{0,0}} {C : Cat} {M N : Source J C} {R T : Target J C}
    {K L : Simp}

def tensor (M : Source J C) (K : Simp) : Target J C where
  obj a := (M.obj a).const.tensor K
  res f := (M.res f).const.tensor K
  one s := Prod.ext (M.one s.1) rfl
  mul f g s := Prod.ext (M.mul f g s.1) rfl

def unpair (p : Map K (maps M T)) : Change (tensor M K) T where
  val a := {
    val := fun x => {
      app := fun t => ((p.app t.2).val a).app t.1
      natural := fun u t =>
        congrArg (fun v => ((Section.val v a).app (x := x) t.1)) (p.natural u t.2) }
    natural := fun f t => ((p.app t.2).val a).natural f t.1 }
  natural f s := (p.app s.2).natural f s.1

def pair (p : Change (tensor M K) T) : Map K (maps M T) where
  app s := {
    val := fun a => {
      app := fun {x} t => ((p.val a).val x).app (t,s)
      natural := fun f t => (p.val a).natural f (t,s) }
    natural := fun f t => p.natural f (t,s) }
  natural u s := Section.ext fun a => NatMap.ext fun t =>
    ((p.val a).val _).natural u (t,s)

theorem pair_unpair (p : Map K (maps M T)) : pair (unpair p) = p :=
  Map.ext fun _ => Section.ext fun _ => NatMap.ext fun _ => rfl

theorem unpair_pair (p : Change (tensor M K) T) : unpair (pair p) = p := by
  cases p
  rfl

end WeakUnits.Theta.Indexed.Parameters
