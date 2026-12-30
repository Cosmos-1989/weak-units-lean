module
public import WeakUnits.ReindexAssignments

@[expose] public section

/-! # The nonempty path model freely adjoins the specified edges -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

abbrev Fibre {W : Type} (s : I → W) (w : W) := {i : I // s i = w}

namespace Assignment
variable (u : Assignment L b A)

def eval (w) (i : Fibre b w) : (L.layer A).X ((L.base u.inc).map w) :=
  cast (congrArg (L.layer A).X ((u.side i.val).trans (congrArg (L.base u.inc).map i.property)))
    (u.val i.val).2

theorem eval_val (i : I) : (⟨_,u.eval (b i) ⟨i,rfl⟩⟩ : Total (L.layer A)) = u.val i := by
  apply Sigma.ext ((u.side i).symm)
  exact cast_heq _ _

end Assignment

namespace Canonical

variable (s : I → (objects O).Ends)

abbrev paths := free₁ (Fibre s)

def edges : Assignment at₁ (P := onObjectsOnly O) s (paths s) where
  inc := ⟨id, Bundle.void _ _, Bundle.void _ _, Bundle.void _ _, Bundle.void _ _⟩
  val i := ⟨s i,includeGen _ (G := Fibre s) ⟨i,rfl⟩⟩
  side _ := rfl

theorem free_paths : (edges s).Free := by
  intro B u
  let f : StrictMap (paths s) B :=
    ⟨u.inc.obj,Bundle.extend _ u.eval,Bundle.void _ _,Bundle.void _ _,Bundle.void _ _⟩
  have hf : (edges s).push f = u :=
    Assignment.ext (Short.ext₀ rfl) u.eval_val
  refine ⟨f,hf,fun g hg => ?_⟩
  have h := hg.trans hf.symm
  have e : g.obj = f.obj := congrArg (fun q => q.inc.obj) h
  refine Short.ext₁ e (Bundle.generate (congrArg (fun z => (onObjects z).next) e) ?_)
  rintro w ⟨i,rfl⟩
  exact congrArg (fun q => q.val i) h

end Canonical

end
end WeakUnits.Theta.Indexed.Computads
