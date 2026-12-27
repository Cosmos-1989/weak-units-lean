module
public import WeakUnits.DenseRim
public import WeakUnits.NativeEquivalence

@[expose] public section

/-! # Globular truncation of the completed marked nerve by induction on hom objects -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {A' : Layer T} {N' : System A'.next (site n)}
    {p : Step f A A'} {m : Map p.next N N'} {x y : A.X a}
open Outer.DK (sends onHom onHomAt)

variable {D : FamilyOf (n := n+1) (extend h N)} {D' : FamilyOf (n := n+1) (extend h N')}
    (e : Preserves (n := n+1) (String.extendMap m h) D D')

open Outer.Action (vertex_src vertex_dst rel_iff)
open Outer (arr ob dom cod Same)
open Family.Mark (positive_leg)
variable {z : A.X a}

open Slice
variable (D)

variable {Y Z : Pre (theta (n+1))} {u : Transform Y Z}

theorem push_truncated (k : CompleteSegal Y) (l : CompleteSegal Z)
    (w : Pointwise u) (g : (topRim n).ZeroFibres Y) :
    (topRim n).ZeroFibres Z := by
  obtain ⟨r,e,t⟩ := w.local.inverse k l
  exact (topRim n).reflect (f := r) l.fibrant.injective k.fibrant.injective
    (fun x => ⟨u.val x,Realization.at_shape t x,Realization.at_shape e x⟩) g

variable {N : System A.next (site (n+1))} {D : FamilyOf (n := n+2) (extend h N)}

theorem upper_truncated (c : Correct D) (k : ∀ b, (topRim n).ZeroFibres (realize (down D b))) (a) :
    (topRim (n+1)).ZeroFibres (realize (D a)) := by
  apply Outer.Disk.higher (Realization.complete _).fibrant (dense (D a))
  intro x y
  exact push_truncated (Realization.complete _) (complete (bd x y) _ (Realization.complete _))
    (c (bd x y)) (k (bd x y))

theorem zero_shape {N : System S (site 0)} (D : FamilyOf N) (a) :
    Pasting.Truncated ((realize (D a)).obj (theta 0).pt) :=
  (Pasting.Truncated.iff_of_equiv (Pasting.discrete_kan _)
    (object_kan (Realization.complete _).fibrant.injective _) (ground_equivalence D a _)).mp
      (Pasting.discrete_truncated _)

variable {N : System A.next (site 0)} {D : FamilyOf (n := 1) (extend h N)}

theorem first_truncated (c : Correct D) (a) : (topRim 0).ZeroFibres (realize (D a)) := by
  apply Outer.Disk.lowest (Realization.complete _).fibrant (dense (D a))
  intro x y
  have r := complete (bd x y) (insert (D a)) (Realization.complete _)
  apply (Pasting.Truncated.iff_of_equiv
    (object_kan (Realization.complete _).fibrant.injective _)
    (object_kan r.fibrant.injective _) (c (bd x y) (theta 0).pt)).mp
  exact zero_shape (down D) (bd x y)

end Labels
end Native
end
end WeakUnits.Cells
