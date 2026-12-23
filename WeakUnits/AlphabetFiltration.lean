module
public import WeakUnits.FreeAlphabet
public import WeakUnits.ComparisonDegrees

@[expose] public section

/-! # The relative filtration of a pure nerve by composite terms -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite
open Diagram
namespace Alphabet
open Theta.Positive.PureSite.Term
variable {N : System initial.{0} (site n)} {E : Type} (L : Alphabet N E)

abbrev Word (N : System initial.{0} (site n)) := Cell (pureNerve N)
abbrev letter (i : E) : Word N := (L.name i).2
def generated (x : Word N) := ∃ i, L.letter i = x

theorem injective : Function.Injective L.letter := by
  intro i j e
  exact L.distinct (congrArg (fun x : Word N => (⟨PUnit.unit,x⟩ : CellsAt N)) e)

theorem generated_iff (x : Word N) : L.generated x ↔ weight N PUnit.unit L.arity x = 1 := by
  refine Iff.trans ?_ (L.detect ⟨PUnit.unit,x⟩).symm
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,e⟩
    exact ⟨i,eq_of_heq (Sigma.mk.inj e).2⟩

theorem atomic : AtomicFamily L.generated :=
  fun x k => Diagram.atomic L.nontrivial ((L.generated_iff x).mp k)

theorem components (x : Word N) (w : ¬ L.generated x) :
    ∃ i, Obstruction.Connected (presentations x).Hom i := by
  have v : 0 < weight N PUnit.unit L.arity x := L.arity.pos (a := PUnit.unit) x
  have ne : weight N PUnit.unit L.arity x ≠ 1 := fun k => w ((L.generated_iff x).mpr k)
  exact Diagram.connected L.descent L.decomposes (by omega)

variable {D : Word N → Prop} (f : PureSite.Term.Closed D) (i : ∀ ⦃x⦄, L.generated x → D x)

def family : Range (pureNerve N) :=
  Range.ofRank (AtomicFamily.closed L.atomic) f i (Diagram.ranked L.measured)

theorem connected (w : (L.family f i).New) : (L.family f i).Connected w :=
  L.components w.val w.property.2

def problem {Y : Pre (siteCat n)} (e : Fin 2 → (space (sections f) Y).obj 0) : Source Y :=
  ⟨_,L.family f i,L.atomic,e⟩

end Alphabet

end Native
end
end WeakUnits.Cells
