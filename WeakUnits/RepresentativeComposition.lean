module
public import WeakUnits.MappedGlobe

@[expose] public section

/-! # Functor laws on the three vertices of the positive comparison span -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

open Cells Computad.Ambient Theta.Positive
namespace Representative
variable {U : Representative X} {V : Representative Y} {W : Representative Z}
    {x : (theta 4).Obj} {m : Nat}

namespace Morphism
variable (p : Morphism U V) (q : Morphism V W)

def id (U : Representative X) : Morphism U U := ⟨Tower.Arrow.id U.tower⟩
def seq (p : Morphism U V) (q : Morphism V W) : Morphism U W :=
  ⟨p.toArrow.seq q.toArrow⟩

theorem unique {r : Morphism U V} (e : p.target = r.target)
    (a : Tower.Induced p.gen p.target) (b : Tower.Induced r.gen r.target) : p = r := by
  have l := a.only (e.symm ▸ b : Tower.Induced r.gen p.target)
  rcases p with ⟨⟨g,h,t⟩⟩
  rcases r with ⟨⟨g',h',t'⟩⟩
  change g = g' at e
  change h = h' at l
  cases e
  cases l
  rfl

theorem transfer_id (U : Representative X) : (id U).transfer = Transfer.id U.D :=
  Transfer.ext rfl (Tower.Arrow.nerve_id U.tower)
theorem transfer_seq : (p.seq q).transfer = p.transfer.seq q.transfer :=
  Transfer.ext rfl (p.toArrow.nerve_seq q.toArrow)

theorem strict_id (U : Representative X) :
    (id U).strict = StrictMap.ident U.model :=
  (congrArg Transfer.strictMap (transfer_id U)).trans (Transfer.map_id U.D)

theorem strict_seq : (p.seq q).strict = p.strict.seq q.strict :=
  (congrArg Transfer.strictMap (p.transfer_seq q)).trans (p.transfer.map_seq q.transfer)

theorem positive_id (U : Representative X) :
    (id U).positive = U.grids.discrete.id := by
  apply Mor.ext
  intro x n t
  exact Subtype.ext (congrArg (fun f : NatMap U.tower.nerve U.tower.nerve =>
    f.app (x := x) t.val) (Tower.Arrow.nerve_id _))

theorem positive_seq : (p.seq q).positive = p.positive.seq q.positive := by
  apply Mor.ext
  intro x n t
  exact Subtype.ext (congrArg (fun f : NatMap U.tower.nerve W.tower.nerve =>
    f.app (x := x) t.val) (p.toArrow.nerve_seq q.toArrow))

theorem between_id (U : Representative X) : (id U).between = U.bridge.id := rfl
theorem between_seq : (p.seq q).between = p.between.seq q.between := rfl
end Morphism
end Representative
end
end WeakUnits.Rewriting.Construction
