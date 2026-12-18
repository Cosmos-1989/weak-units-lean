module
public import WeakUnits.RelabellingLayers

@[expose] public section

/-! # Functoriality of the separated layers under maps commuting with erasure -/
namespace WeakUnits.Theta
open Site
namespace Erasure

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


noncomputable section
open Expansion (Cartesian OnTotal)
open Cellular (Shapes Layers)
variable {A : Part K} {B : Part L}

namespace Over
variable {W : Weights B} (u : Over A W) {q : Key B}

variable {M : SetPre (theta n)} {G : Part M} (v : Over G W)
    (f : NatMap K M) (h : f.seq v.map = u.map)

include h

theorem projects_map (s : K.obj a) : v.map.app (f.app s) = u.map.app s :=
  congrArg (fun e => NatMap.app e s) h

theorem old_map (s : K.obj a) : G.has (f.app s) ↔ A.has s := by
  rw [← v.domain,u.projects_map v f h,u.domain]

theorem relabel (z : Key A) (e : u.code z = q) :
    ∃ (t : Key G) (d : v.code t = q), (u.cell z e).seq f = v.cell t d := by
  let t : Key G := ⟨f.app z.val,fun a => z.property ((u.old_map v f h _).mp a)⟩
  have d : v.code t = q := Subtype.ext ((u.projects_map v f h z.val).trans (congrArg Subtype.val e))
  refine ⟨t,d,Unfold.Assignment.from_interior ?_⟩
  intro x s k
  change f.app ((u.assign z e).map.app _) = (v.assign t d).map.app _
  rw [Unfold.Assignment.at_inside,Unfold.Assignment.at_inside]
  have r := (u.operation s k z e).choose_spec.1
  exact (v.operation s k t d).choose_spec.2 _
    ⟨(f.natural _ _).symm.trans (congrArg _ r.1),(u.projects_map v f h _).trans r.2⟩

theorem maps : Cellular.Maps u.layers v.layers f := by
  refine ⟨fun s => (u.old_map v f h s).mpr,?_⟩
  rintro i _ ⟨z,e,rfl⟩
  exact u.relabel v f h z e
end Over
end
end Erasure
end WeakUnits.Theta
