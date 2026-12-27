module
public import WeakUnits.NativeTriangles
public import WeakUnits.RealizedUnits

@[expose] public section

/-! # Detecting identities and isomorphisms in the truncation of each realized layer -/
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

def comparison (c : Correct D) (a : B) :
    Outer.Comparison (C := theta n) (W := site n) (X := realize (D a))
      (Boundary.closed (site (n+1)) _) (localLayer (atoms N) a) ⟨d,h⟩ rfl where
  point := fun {_} x => atObj D (a := a) x
  label := fun {b} t => (vertex D (b := (projection A a).next.map b) t).val
  source := fun {_ x y} t => vertex_src (vertex D (b := bd (a := a) x y) t)
  target := fun {_ x y} t => vertex_dst (vertex D (b := bd (a := a) x y) t)
  triangles := fun {_ x y z} => triangle D (a := a) (x := x) (y := y) (z := z)
  onto := fun {_} => covers D c (a := a)

theorem detects (c : Correct D) (a : B) :
    (comparison D c a).Detects (restriction a (ClassOf (down D))) :=
  fun b s t => equivalent D c (b := (projection A a).next.map b) s t

theorem regular (a : B) : Outer.Regular (C := theta n) (W := site n) (X := realize (D a))
    (Boundary.closed (site (n+1)) _) :=
  Outer.regular (S := Support.thetaSystem n)
    (Boundary.good (Realization.complete (D a)).fibrant (site (n+1)))
    (Outer.Total.first (Realization.complete (D a)).complete)

theorem adjacent (c : Correct D) :
    Related D = Adjacent (atoms N) ⟨d,h⟩ rfl (ClassOf (down D)) := by
  funext a x y
  apply propext
  symm
  apply ((comparison D c a).descend (regular D a) (detects D c a) (a := ()) x y).trans
  refine ⟨fun l => l.components,fun u => ?_⟩
  have q : Components.Path (ob (C := theta n) (realize (D a))).edges (atObj D x) (atObj D y) :=
    Quotient.exact u
  apply q.map id
  rintro _ _ ⟨v,rfl,rfl⟩
  exact ⟨v,rfl,rfl,(),rfl⟩

theorem identity_classes (c : Correct D) : HasUnits (atoms N) ⟨d,h⟩ rfl (ClassOf (down D)) :=
  fun a x => (comparison D c a).units (regular D a).binary (detects D c a) () x

theorem weak_units (c : Correct D) (s : Cells.Hom (atoms N) x x) :
    Outer.Comparison.WeakUnit (U := nodes A a) (a := ()) (x := (show (nodes A a).X () from x)) (comparison D c a) s ↔
      Acts (atoms N) ⟨d,h⟩ rfl (ClassOf (down D)) s :=
  Outer.Comparison.weak_unit (U := nodes A a) (a := ()) (x := (show (nodes A a).X () from x)) (comparison D c a) (J := Support.thetaSystem n)
    (Boundary.good (Realization.complete (D a)).fibrant (site (n+1))) (detects D c a) s

end Labels
end Native
end
end WeakUnits.Cells
