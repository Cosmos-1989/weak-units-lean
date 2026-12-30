module
public import WeakUnits.RealizedClassAction

@[expose] public section

/-! # The ordinary essential surjectivity condition in the realized DK test -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open RealizedProduct (Same)
open Pasting.Translation (on_equal on_equal')
variable (r : (step h A U).Recursive) {i j k l : A.X a}

namespace Classes
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {f : FaceMap S T} {F : Step f A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : (Strict.step (h := h) F p).Marked)
    (s : (step h A' V).Recursive) (E : Binary h V (f.map a))

theorem essential :
    Ordinary.EssentiallySurjective (functor D r e s E) ↔
      ∀ y, ∃ x, equivalent (step h A' V) (f.map a) (F.val a x) y := by
  constructor
  · intro g y
    obtain ⟨x,⟨b⟩⟩ := g y
    exact ⟨x,(iso_iff E s _ _).mp ⟨b.symm⟩⟩
  intro g y
  obtain ⟨x,b⟩ := g y
  obtain ⟨d⟩ := (iso_iff E s _ _).mpr b
  exact ⟨x,⟨d.symm⟩⟩

def induced (a : B) :=
  functor (exists_binary r a) r e s (exists_binary s _)

theorem test :
    (Strict.step (h := h) F p).cellDK ↔
      (∀ a, Ordinary.EssentiallySurjective (induced r e s a)) ∧
      ∀ a (x y : A.X a), Realization.Pointwise ((Strict.inner e).action (bd x y)) := by
  rw [Strict.cellDK]
  refine and_congr (forall_congr' fun a =>
    (essential (exists_binary r a) r e s (exists_binary s _)).symm) ?_
  exact (Strict.pointwise_cells r.tail s.tail (Strict.inner e)).symm.trans
    ⟨fun b _ x y => b (bd x y),fun b ⟨a,x,y⟩ => b a x y⟩

theorem ordinary_equivalence (v : (Strict.step (h := h) F p).cellDK) (a : B) :
    Ordinary.Equivalence (induced r e s a) := by
  have k := (test r e s).mp v
  refine ⟨fun i j => ?_,k.1 a⟩
  have l := k.2 a i j (theta n).pt
  refine ⟨injective_of_equiv l,fun t => ?_⟩
  refine Quotient.inductionOn t fun x => ?_
  obtain ⟨y,b⟩ := l.onto x
  exact ⟨(spaceAt U i j).cls y,b⟩

end Classes

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
