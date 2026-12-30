module
public import WeakUnits.RowModelSumIso
public import WeakUnits.RowModelBinary
public import WeakUnits.StrictSourceSums

@[expose] public section

/-! # Small coproducts of represented diagrams with their actual strict inclusions -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
open Assembly.Coproduct (injection)
variable {I : Type} {E L : I → Space (site n)}
    {D : ∀ i, Marking (globes n) (E i)} {K : ∀ i, Marking (globes n) (L i)}
def many (p : ∀ i, Marking.Hom (D i) (K i)) :
    Marking.Hom (Assembly.marks D) (Assembly.marks K) :=
  ⟨Assembly.arrowSum (fun i => (p i).map),fun i t h => (p t.1).keep i t.2 h⟩

theorem many_cancel (p : ∀ i, Marking.Hom (D i) (K i)) (q : ∀ i, Marking.Hom (K i) (D i))
    (e : ∀ i, (p i).seq (q i) = Marking.Hom.unit (D i)) :
    (many p).seq (many q) = Marking.Hom.unit (Assembly.marks D) :=
  congrArg (many (D := D) (K := D)) (funext e)

variable (Y : ∀ i, ModelFor (D i))
abbrev models (i : I) := (Y i).obj

def sum : ModelFor (Assembly.marks D) :=
  (Union.Real.model (models Y)).change
    (many (fun i => (Y i).encode)) (many (fun i => (Y i).decode))
    (many_cancel _ _ (fun i => (Y i).left)) (many_cancel _ _ (fun i => (Y i).right))

theorem sum_inclusion (i : I) :
    read (Y i) (sum Y) (Union.Real.inc (models Y) i) = injection D i := by
  let u := many (fun i => (Y i).encode)
  have e := Union.Real.at_inclusion (models Y) i
  refine (congrArg (fun t => (Y i).decode.seq (Marking.Hom.seq t u)) e).trans ?_
  exact congrArg (fun t : Marking.Hom (D i) (D i) => t.seq (injection D i)) (Y i).right

theorem map_inclusion (i : I) :
    map (Y i) (sum Y) (injection D i) = Union.Real.inc (models Y) i :=
  (congrArg (map (Y i) (sum Y)) (sum_inclusion Y i).symm).trans (map_read _ _ _)

end ModelFor
end
end WeakUnits.Cells.Native
