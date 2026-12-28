module
public import WeakUnits.SmallSegalDK

@[expose] public section

/-! # Every supported stage of the large complete Segal reflector has the same universal property -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)

namespace Stage
open Kan.Localization (Generator)
variable {S : Part T}

abbrev obj (S : Part T) := Tree.stage (Generator CSS.Tests) (endMap T) S
abbrev inj (S : Part T) := Tree.includeAll (Generator CSS.Tests) (endMap T) S
abbrev η (S : Part T) := Tree.unit (Generator CSS.Tests) (endMap T) S

theorem mono (S : Part T) : Mono (inj S) :=
  fun p k _ _ h => Subtype.ext (congrArg (fun z : (CSS.completion T).pt p k => z.val) h)

theorem commutes (S : Part T) : (η S).comp (inj S) = (incl S).comp (CSS.unit T) := rfl

theorem complete (S : Part T) : CSS.Complete (obj S) :=
  (Localization.object_iff _ _).mpr (Tree.right (Generator CSS.Tests) (endMap T) S)

theorem universal (S : Part T) (h : CSS.Complete Z) :
    Trivial (Kan.restrict (η S) Z) :=
  (restrict_criterion _ _).mpr fun V => Tree.lift S _ (h.params V)

def chart (j : Hom A T) : Hom A (range j).obj :=
  ⟨fun x => ⟨j.app x,x,rfl⟩,fun b s x => Subtype.ext (j.nat b s x)⟩

theorem chart_inv {j : Hom A T} (d : Mono j) : Invertible (chart j) := by
  have l : (chart j).comp d.decode = Hom.id _ := Hom.ext fun x => d.origin x
  have r : d.decode.comp (chart j) = Hom.id _ :=
    Hom.ext fun x => Subtype.ext (app_eq d.onto x)
  exact ⟨d.decode,by rw [l]; exact .refl _,by rw [r]; exact .refl _⟩

abbrev seed (j : Hom A T) := (chart j).comp (η (range j))

theorem reflects {j : Hom A T} (d : Mono j) : Reflects (seed j) :=
  ⟨complete _,fun {_} k => (universal _ k).invertible.comp ((chart_inv d).before _).zero⟩

theorem fixed {j : Hom A T} (d : Mono j) (h : Line.Segal A) (a : Tuple A m) :
    Invertible (fibreNat (seed j) a) :=
  (reflects d).fixed h a

theorem support (g : Hom A (CSS.completion T)) :
    ∃ w : Family T, ∀ S : Part T, w.In S →
      ∃ v : Hom A (obj S), v.comp (inj S) = g :=
  Tree.factor g

end Stage

end
end WeakUnits.Rezk.Kan.Basis
