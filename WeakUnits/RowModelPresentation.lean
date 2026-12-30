module
public import WeakUnits.FibreEquivalences

@[expose] public section

/-! # Lifting diagrams of marked positive nerves to strict globular models -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
/-- An actual isomorphism of marked diagrams before localization. -/
structure ModelFor (A : Marking (globes n) P) where
  obj : Model n
  encode : Marking.Hom (Decoding.weakUnits obj) A
  decode : Marking.Hom A (Decoding.weakUnits obj)
  left : encode.seq decode = Marking.Hom.unit _
  right : decode.seq encode = Marking.Hom.unit _

namespace ModelFor
variable (X : ModelFor A) (Y : ModelFor F) (Z : ModelFor G)

def own (U : Model n) : ModelFor (Decoding.weakUnits U) :=
  ⟨U,Marking.Hom.unit _,Marking.Hom.unit _,rfl,rfl⟩

def fibre {C : Type} {e w : Nat} {T : Signature C e w} {V : Tower w T n}
    (r : V.Recursive) (b : e+n ≤ w) (a : C) : ModelFor (V.marks a) :=
  ⟨Shift.model V r b a,Shift.includeAt r b a,Shift.restrictAt r b a,
    Shift.into_back _ _ _ _,Shift.back_into _ _ _ _⟩

def map (u : Marking.Hom A F) : Arrow X.obj Y.obj :=
  Decoding.lift (X.encode.seq (u.seq Y.decode))

theorem lift_eq (u : Marking.Hom A F) :
    Decoding.marked (map X Y u) = X.encode.seq (u.seq Y.decode) :=
  Decoding.marked_lift _

theorem marked_inj {U V : Model n} {p q : Arrow U V}
    (e : Decoding.marked p = Decoding.marked q) : p = q :=
  (Decoding.lift_marked p).symm.trans ((congrArg Decoding.lift e).trans
    (Decoding.lift_marked q))

theorem map_id : map X X (Marking.Hom.unit _) = Globular.Arrow.id _ := by
  apply marked_inj
  refine (X.lift_eq X _).trans (X.left.trans ?_)
  apply Marking.Hom.ext
  change _ = (Globular.Arrow.id X.obj).read.onNerve.mor PUnit.unit
  rw [Globular.Arrow.read_id]
  exact Mor.ext fun t _ z => (Tower.Strict.app_id X.obj.val t PUnit.unit z).symm

theorem map_square (u : Marking.Hom A F) :
    (Decoding.marked (map X Y u)).seq Y.encode = X.encode.seq u := by
  rw [lift_eq]
  exact congrArg (fun l => X.encode.seq (u.seq l)) Y.right

end ModelFor

end
end WeakUnits.Cells.Native
