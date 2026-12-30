module
public import WeakUnits.FreeIdentification

@[expose] public section

/-! # Changing lower skeleta in the universal property -/
namespace WeakUnits.Theta.Indexed.Computads
open Cells Cells.Plane Cells.Native Cells.Native.Levels
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q R A B C : Four.{0}}
    {I J K O : Type} {b : I → L.wall P}

namespace Assignment
variable (u : Assignment L b A) (e : Identification Q P)

abbrev mapped (L : CellLevel n) (e : Identification Q P) (b : I → L.wall P) :=
  fun i => (L.base e.inv).map (b i)

def rebase : Assignment L (mapped L e b) A where
  inc := e.hom.seq u.inc
  val := u.val
  side i := by
    rw [u.side]
    have h := congrArg L.base e.backward
    rw [L.compose, L.unit] at h
    have k := congrArg (fun f => f.map (b i)) h
    rw [L.compose]
    exact congrArg (L.base u.inc).map k.symm

def descend (v : Assignment L (mapped L e b) B) : Assignment L b B where
  inc := e.inv.seq v.inc
  val := v.val
  side i := by
    rw [v.side, L.compose]
    rfl

theorem recover (v : Assignment L (mapped L e b) B) : (descend e v).rebase e = v := by
  refine ext ?_ (fun _ => rfl)
  exact congrArg (fun f => f.seq v.inc) e.forward

theorem back : descend e (u.rebase e) = u := by
  refine ext ?_ (fun _ => rfl)
  exact congrArg (fun f => f.seq u.inc) e.backward

theorem rebase_free (a : u.Free) : (u.rebase e).Free := by
  intro B v
  obtain ⟨f,h,hf⟩ := a (descend e v)
  refine ⟨f,?_,fun g l => hf g ?_⟩
  · change (u.push f).rebase e = v
    rw [h,recover]
  · change (u.push g).rebase e = v at l
    rw [← l,back]

end Assignment

end
end WeakUnits.Theta.Indexed.Computads
