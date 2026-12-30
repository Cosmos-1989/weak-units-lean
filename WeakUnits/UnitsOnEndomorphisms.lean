module
public import WeakUnits.ConjugateActions
public import WeakUnits.TranslationNaturality

@[expose] public section

/-! # Preservation and reflection require equivalence only on one endomorphism object -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {q : FaceMap S T} {F : Step q A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked) (s : V.Recursive) (E : Binary h V (q.map a))
    {i j k : A.X a}
open Labels (arrowAt)

variable (R : (step h A U).Recursive) (S' : (step h A' V).Recursive)

include R S' in
theorem transport_unit (x : A.X a)
    (v : Realization.Pointwise (e.action (bd x x))) (u : U.layer.X (bd x x)) :
    WeakUnit D u ↔ WeakUnit E (image p u) := by
  obtain ⟨z,b⟩ := all_weak R D x
  obtain ⟨z',b'⟩ := all_weak S' E (F.val a x)
  let g := RealizedProduct.inverse (f := e.action (bd x x))
    (Realization.complete _).fibrant.injective (Realization.complete _).fibrant.injective v
  exact (by_left D R.tail b u).trans ((identity_square g (left_natural D R.tail e S'.tail E u x)).trans
    (by_left E S'.tail b' _).symm)

include e in
theorem preserves_from_ends (R : (step h A U).Recursive) (S' : (step h A' V).Recursive)
    (v : ∀ a (x : A.X a), Realization.Pointwise (e.action (bd x x))) :
    Strict.keepsCells h F p := by
  intro b y u d
  let D := exists_binary R b
  let E := exists_binary S' (q.map b)
  exact (weak_iff S' E _).mp ((transport_unit D e E R S' y (v b y) u).mp ((weak_iff R D _).mpr d))

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
