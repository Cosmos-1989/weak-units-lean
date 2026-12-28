module
public import WeakUnits.LabelledEdges

@[expose] public section

/-! # Constructing a labelled one-simplex from an arrow -/

namespace WeakUnits.Rezk.Kan.MG
open Ordinary (Relative)
open Tamsamani Transfer
open Classical
noncomputable section
variable {A : Relative.{1,0}} {I : Type} {U : I → A.Obj} {m k l : Nat}

namespace Labelled

def pointChain (A : Relative.{1,0}) (U : I → A.Obj) (i : I) (m : Nat) : Labelled A U m :=
  ⟨fun _ => i,fun _ => A.one _,fun _ => rfl,fun _ _ => A.left _⟩

variable {a b : I}

def pair (a b : I) (i : Fin 2) := if i.val = 0 then a else b

def short (f : A.Hom (U a) (U b)) : Route.Links A (U ∘ pair a b) :=
  Fin.cases f (fun i => Fin.elim0 i)

def segment (f : A.Hom (U a) (U b)) : Labelled A U 1 :=
  join (pair a b) (short (A := A) (U := U) (a := a) (b := b) f)

theorem value (f : A.Hom (U a) (U b)) :
    (segment (A := A) (U := U) (a := a) (b := b) f).edge 0 = f :=
  edge_join _ _ _

theorem determine {f g : A.Hom (U a) (U b)}
    (e : segment (A := A) (U := U) (a := a) (b := b) f =
      segment (A := A) (U := U) (a := a) (b := b) g) : f = g := by
    have r := read e
    exact eq_of_heq (HEq.trans (heq_of_eq (value (A := A) (U := U) (a := a) (b := b) f).symm)
      (r.trans (heq_of_eq (value (A := A) (U := U) (a := a) (b := b) g))))

end Labelled

end
end WeakUnits.Rezk.Kan.MG
