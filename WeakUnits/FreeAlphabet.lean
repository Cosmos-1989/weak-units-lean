module
public import WeakUnits.FreeLetters

@[expose] public section

/-! # Tracking the original generators through iterated positive nerves -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}

namespace Alphabet
variable {E : Type}

def pack (h : d < 4) (N : System A.next (site n)) (x : CellsAt N) : CellsAt (grow h N) :=
  ⟨x.1.wall,String.bead (N := N) x.2⟩

def unpack (h : d < 4) (N : System A.next (site n)) (x : CellsAt (grow h N)) : CellsAt N :=
  String.peel N (topGlobe n).obj x

theorem unpack_pack (x : CellsAt N) : unpack h N (pack h N x) = x := rfl

theorem pack_unpack (x : CellsAt (grow h N)) : pack h N (unpack h N x) = x := by
  rcases x with ⟨a,s⟩
  obtain ⟨_,_,u,rfl⟩ := String.as_bead (N := N) (x := (topGlobe n).obj) s
  rfl

def step (h : d < 4) (L : Alphabet N E) : Alphabet (grow h N) E where
  arity := Arity.raised h L.arity
  measured := Measured.step h L.measured
  nontrivial := Nontrivial.step h L.nontrivial
  decomposes := Decomposes.step h L.decomposes
  descent := L.descent.step h
  name i := pack h N (L.name i)
  distinct := fun _ _ k => L.distinct (congrArg (unpack h N) k)
  detect x := by
    refine (L.detect (unpack h N x)).trans ?_
    constructor
    · rintro ⟨i,q⟩
      exact ⟨i,(congrArg (pack h N) q).trans (pack_unpack x)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩

end Alphabet

end Native
end
end WeakUnits.Cells
