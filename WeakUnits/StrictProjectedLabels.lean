module
public import WeakUnits.UniversalDecompositions
public import WeakUnits.StrictCollapseDescent

@[expose] public section

/-! # From strict factorizations to arbitrary tests one dimension higher -/
namespace WeakUnits.StrictTower.Description
open Theta Theta.Site Theta.Collapse Theta.Dimension
noncomputable section
variable {V : Cartesian} {n : Nat} (D : Description V n)
    {A : V.Obj} {x : (theta (n+1)).Obj}
local notation "R" => Reduction.top n

abbrev Over (x : (theta (n+1)).Obj) (a : V.Hom (D.shape ((R).r.obj x)) A) :=
  Projected.upper (D.tests.nerve A) x a
variable {a : V.Hom (D.shape ((Reduction.top n).r.obj x)) A}
    {y : (theta n).Obj}

/-- A strict map out of the truncated shape decodes as a decomposition on the site. -/
def decompose (f : V.Hom (D.shape ((R).r.obj x)) (D.shape y))
    (b : V.Hom (D.shape y) A) (u : D.OnGenerators b) (v : V.mul f b = a) :
    Projected.lower (D.tests.nerve A) x a :=
  ⟨y,D.decode f,b,on_generators ((D.generators_iff _).mp u),
    (congrArg (fun g => V.mul g b) (D.on_decode f)).trans v⟩

namespace ReductionOf
variable {D} (r : D.ReductionOf a)

def ambient : D.Over x a :=
  Projected.lift (D.decompose r.collapse r.label r.generators r.recovers)

theorem formula :
    (r.ambient (x := x)).map = (theta (n+1)).mul ((R).projection x)
      ((R).i.map (D.decode r.collapse)) :=
  Projected.expand _

theorem ambient_split : Split (r.ambient (x := x)).map := by
  apply (Projected.split (x := x) (D.decode r.collapse)).mpr
  apply (D.shrink_iff _).mp
  rw [D.on_decode]
  exact r.split

theorem ambient_initial (h : Effective (D.tests.nerve A)) :
    (r.ambient (x := x)).Initial :=
  Decomposition.initial h.raise r.ambient_split

theorem ambient_unique (p : D.Over x a) (u : Split p.map) : p = r.ambient :=
  Decomposition.rigid u r.ambient_split

end ReductionOf

end
end WeakUnits.StrictTower.Description
