module
public import WeakUnits.UniversalEdges

@[expose] public section

/-! # Universal assignments of two-cells with arbitrary prescribed parallel paths -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

namespace Canonical
variable {E : (objects O).Ends → Type} (s : J → (PathCode.paths E).Ends)

abbrev planes := free₂ (Fibre s)

def faces : Assignment at₂ (P := free₁ E) s (planes s) where
  inc := ⟨id, Step.ident _,Bundle.void _ _,Bundle.void _ _,Bundle.void _ _⟩
  val i := ⟨s i,includeGen _ (G := Fibre s) ⟨i,rfl⟩⟩
  side _ := rfl

theorem free_planes : (faces s).Free := by
  intro B u
  let f : StrictMap (planes s) B :=
    ⟨u.inc.obj,u.inc.one,Bundle.extend _ u.eval,Bundle.void _ _,Bundle.void _ _⟩
  have hf : (faces s).push f = u :=
    Assignment.ext (Short.ext₁ rfl rfl) u.eval_val
  refine ⟨f,hf,fun g hg => ?_⟩
  have h := hg.trans hf.symm
  have e : g.one.pack = f.one.pack := congrArg (fun q => q.inc.one.pack) h
  refine Short.ext₂ (congrArg (fun q => q.inc.obj) h) e
    (Bundle.generate (congrArg Step.nextMap e) ?_)
  rintro w ⟨i,rfl⟩
  exact congrArg (fun q => q.val i) h

end Canonical

end
end WeakUnits.Theta.Indexed.Computads
