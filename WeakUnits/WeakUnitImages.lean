module
public import WeakUnits.ForwardTranslation
public import WeakUnits.ReflectWeakUnits

@[expose] public section

/-! # Passing translations to a surjective image of a marked row -/

namespace WeakUnits.Cells.Native.Labels.Arrays
open Theta Theta.Site Theta.Positive Theta.Strings
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags oneLink)
open Unital.Extension.Pin (unitStep)
open Realization (insert realize send Pointwise)
open Pasting (HEquiv)
noncomputable section
variable {B C : Type} {n d l k : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {a : B} {A : Layer S} {A' : Layer T}
    {N : System A.next (site n)} {N' : System A'.next (site n)}
    {h : d < 4} {p : Step f A A'} {m : Map p.next N N'} {x y z : A.X a}
    {D : FamilyOf N} {D' : FamilyOf N'} (e : Preserves m D D')
    {t : (theta n).Obj}
namespace ChangeRows
open Pasting.Translation (forward)
variable {U : FamilyOf (n := n+1) (extend h N)} {U' : FamilyOf (n := n+1) (extend h N')}
    (r : Preserves m (down U) (down U')) (g : EquivAll r)
    (w : Closed h (down U) a) (w' : Closed h (down U') (f.map a))

include e in
theorem sends_class {b : A.Ends} (v u : (atoms N).X b)
    (k : ClassOf D b v u) :
    ClassOf D' _ ((m.atShape (theta n).pt).val _ v) ((m.atShape (theta n).pt).val _ u) := by
  unfold ClassOf
  rw [← on_entry e v,← on_entry e u]
  exact congrArg ((send (arrowAt e b)).val (theta n).pt).components k

include r g in
theorem weak_image (s : Function.Surjective (p.val a)) (v : Cells.Hom (atoms N) x x)
    (t : WeakAt (U := U) w v) : WeakAt (U := U') w' (image m v) where
  idem := by
    have v' := sends_class r _ _ t.idem
    have u : (m.atShape (theta n).pt).val (bd x x) (mul h v v) =
        mul h (image m v) (image m v) := (m.atShape _).mult (high h x x x) v v
    rw [u] at v'
    exact v'
  left y b := by
    obtain ⟨y,rfl⟩ := s y
    have v' := forward (component r x x b) (component r x y b) (middle r x x y b)
      (fst r w w' x x y b) (snd r w w' x x y b) (out r w w' x x y b) (g (bd x y) b) (t.left y b)
    exact (congrArg (Pasting.Translation.Test _ _ _) (on_unit r v b)).mp v'
  right y b := by
    obtain ⟨y,rfl⟩ := s y
    have v' := forward (component r x x b) (component r y x b) (middle r y x x b)
      (snd r w w' y x x b) (fst r w w' y x x b) (out r w w' y x x b) (g (bd y x) b) (t.right y b)
    exact (congrArg (Pasting.Translation.Test _ _ _) (on_unit r v b)).mp v'

include r g in
theorem admits_image (c : ∀ b, Closed h (down U') b) (l : Function.Surjective f.map)
    (s : ∀ a, Function.Surjective (p.val a)) (u : Admits U) : Admits U' := by
  refine ⟨c,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := l b
  intro y
  obtain ⟨x,rfl⟩ := s a y
  obtain ⟨v,t⟩ := u.units a x
  exact ⟨image m v,weak_image r g (u.closed _) (c _) (s a) v t⟩

end ChangeRows
end
end WeakUnits.Cells.Native.Labels.Arrays
