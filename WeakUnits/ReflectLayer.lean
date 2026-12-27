module
public import WeakUnits.ReflectWeakUnits

@[expose] public section

/-! # Passage through a layer with surjective vertices and equivariant homs -/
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

/-- Surjectivity on the vertices of the next nerve is literal. -/
theorem vertices (m : Map p.next N N') (h : d < 4)
    (s : ∀ a, Function.Surjective (p.val a)) (a) :
    Function.Surjective (((String.extendMap m h).atShape (theta (n+1)).pt).val a) := by
  intro y
  let z : String N' (f.map a) (Strings.pt (theta n)) := y
  obtain ⟨x,u⟩ := s a (z.node 0 (Nat.le_refl _))
  refine ⟨String.point N x,(String.point_map m x).trans ?_⟩
  exact (congrArg (String.point N') u).trans (String.point_empty z)

variable {U : FamilyOf (n := n+1) (extend h N)} {U' : FamilyOf (n := n+1) (extend h N')}

theorem equiv (r : Preserves (n := n+1) (String.extendMap m h) U U')
    (s : ∀ a, Function.Surjective (p.val a)) (u : Correct U) (v : Correct U')
    (g : EquivAll (next (n := n) (m := m) (h := h) (D := U) (D' := U') r)) : EquivAll r := by
  refine (layer_criterion (n := n) (m := m) (h := h) (D := U) (D' := U') r u v).mpr ⟨?_,g⟩
  intro a y
  obtain ⟨x,rfl⟩ := s a y
  exact ⟨x,rfl⟩

end ChangeRows
end
end WeakUnits.Cells.Native.Labels.Arrays
