module
public import WeakUnits.CompleteProducts

@[expose] public section

/-! # Construction of a product of relative families over a varying base -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (KanFibration KanObject TrivialFibration HEquiv Sub)
variable {I : Type} {R : I → Simp} {T : I → Pre C} {A : Boundary (restrict W X) Z}
    {B : ∀ i, Boundary (restrict W (T i)) (R i)} {S : Support C}

namespace Bundle
open Pasting.Over.Fields (Record)
variable {L : Simp} {B : ∀ i, Boundary (restrict W (T i)) L}
    (r : I → Map Z L) (g : ∀ i, Good (B i) S)

def obj : Pre C where
  obj x := (Pasting.Over.Fields.product r (fun i => (B i).level x)).space
  act f :=
    { app := fun t => ⟨t.key,fun i => ((T i).act f).app (t.item i),
        fun i => ((g i).allMaps f _).trans (t.fits i)⟩
      natural := fun u t => Record.ext rfl fun i => ((T i).act f).natural u (t.item i) }
  ident t := Record.ext rfl fun i => (T i).ident (t.item i)
  comp f h t := Record.ext rfl fun i => (T i).comp f h (t.item i)

def base : Boundary (restrict W (obj r g)) Z where
  proj x := (Pasting.Over.Fields.product r (fun i => (B i).level x)).proj
  fixed _ _ _ := rfl

def output (i : I) : Transform (obj r g) (T i) :=
  ⟨fun _ => ⟨fun t => t.item i,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def pack : Pack (base r g) B where
  proj := output r g
  key := r
  fixed _ _ := rfl
  over i := fun t => t.fits i
  ext := Record.ext
  assemble z t a := ⟨⟨z,t,a⟩,rfl,fun _ => rfl⟩
end Bundle
end
end Boundary
end Positive
end WeakUnits.Theta
