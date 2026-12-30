module
public import WeakUnits.UniversalPlanes

@[expose] public section

/-! # Universal assignments of three-cells on arbitrary parallel two-terms -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

namespace Canonical
variable {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    (s : K → (free (PathCode.paths E).next G).Ends)

abbrev volumes := free₃ (Fibre s)

def solids : Assignment at₃ (P := free₂ G) s (volumes s) where
  inc := ⟨id,Step.ident _,Step.ident _,Bundle.void _ _,Bundle.void _ _⟩
  val i := ⟨s i,includeGen _ (G := Fibre s) ⟨i,rfl⟩⟩
  side _ := rfl

theorem free_volumes : (solids s).Free := by
  intro B u
  let f : StrictMap (volumes s) B :=
    ⟨u.inc.obj,u.inc.one,u.inc.two,Bundle.extend _ u.eval,Bundle.void _ _⟩
  have hf : (solids s).push f = u :=
    Assignment.ext (Short.ext₂ rfl rfl rfl) u.eval_val
  refine ⟨f,hf,fun g hg => ?_⟩
  have h := hg.trans hf.symm
  have e : g.two.pack = f.two.pack := congrArg (fun q => q.inc.two.pack) h
  refine Short.ext₃ (congrArg (fun q => q.inc.obj) h) (congrArg (fun q => q.inc.one.pack) h)
    e (Bundle.generate (congrArg Step.nextMap e) ?_)
  rintro w ⟨i,rfl⟩
  exact congrArg (fun q => q.val i) h

end Canonical

end
end WeakUnits.Theta.Indexed.Computads
