module
public import WeakUnits.MarkedTriangleMap
public import WeakUnits.TranslationReflection

@[expose] public section

/-! # Reflection of both weak translations on a single recursive layer -/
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
open Rect.Prolong.Tables (ProductCompatible)
open Pasting.Translation (reflect flip)
variable {U : FamilyOf (n := n+1) (extend h N)} {U' : FamilyOf (n := n+1) (extend h N')}
    (r : Preserves m (down U) (down U')) (g : EquivAll r)
    (w : Closed h (down U) a) (w' : Closed h (down U') (f.map a))
    (k₀ : ProductCompatible (down U)) (k₁ : ProductCompatible (down U'))

abbrev image (m : Map p.next N N') (v : Cells.Hom (atoms N) x x) :
    Cells.Hom (atoms N') (p.val a x) (p.val a x) := (m.atShape (theta n).pt).val _ v

include r g k₀ k₁ in
theorem weak_at (v : Cells.Hom (atoms N) x x) (t : WeakAt (U := U') w' (image m v)) :
    WeakAt (U := U) w v where
  idem := by
    apply reflects r g
    have e : (m.atShape (theta n).pt).val (bd x x) (mul h v v) =
        mul h (image m v) (image m v) := (m.atShape _).mult (high h x x x) v v
    rw [e]
    exact t.idem
  left y b := by
    apply reflect ((table h w).binary k₀ x x y b)
      ((table h w').binary k₁ (p.val _ x) (p.val _ x) (p.val _ y) b)
      (component r x x b) (component r x y b) (middle r x x y b)
      (fst r w w' x x y b) (snd r w w' x x y b) (out r w w' x x y b) (g (bd x y) b)
    exact (congrArg (Pasting.Translation.Test _ _ _) (on_unit r v b).symm).mp
      (t.left (p.val _ y) b)
  right y b := by
    apply reflect (flip ((table h w).binary k₀ y x x b))
      (flip ((table h w').binary k₁ (p.val _ y) (p.val _ x) (p.val _ x) b))
      (component r x x b) (component r y x b) (middle r y x x b)
      (snd r w w' y x x b) (fst r w w' y x x b) (out r w w' y x x b) (g (bd y x) b)
    exact (congrArg (Pasting.Translation.Test _ _ _) (on_unit r v b).symm).mp
      (t.right (p.val _ y) b)

include r g k₀ k₁ in
theorem admits (c : ∀ a, Closed h (down U) a)
    (s : ∀ b, Function.Surjective ((m.atShape (theta n).pt).val b)) (u : Admits U') :
    Admits U := by
  refine ⟨c,?_⟩
  intro a x
  obtain ⟨y,t⟩ := u.units _ (p.val _ x)
  obtain ⟨v,rfl⟩ := s (bd x x) y
  exact ⟨v,weak_at r g (c a) (u.closed _) k₀ k₁ v t⟩

end ChangeRows
end
end WeakUnits.Cells.Native.Labels.Arrays
