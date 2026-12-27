module
public import WeakUnits.NativeClasses

@[expose] public section

/-! # Composition and lifting of arrows between designated objects -/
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

theorem leg_value {q : Side} {u v : A.X a}
    (r : String N a (rep (theta n).pt 2)) (l : Cells.Hom (atoms N) u v)
    (w : r.along h (leg (theta n).pt q) (positive_leg _ _ _) =
      String.bead (N := N) (x := (theta n).pt) l) :
    ((realize (D a)).act (leg (theta n).pt q)).app
      (((insert (D a)).val _).app (m := 0) r) = (vertex D l).val :=
  ((insert (D a)).natural (n := 0) (leg (theta n).pt q)
    (positive_leg (site n) _ _) r).symm.trans
      (congrArg (((insert (D a)).val _).app (m := 0)) w)

theorem triangle (s : Cells.Hom (atoms N) x y) (t : Cells.Hom (atoms N) y z) :
    Outer.Tri (C := theta n) (realize (D a)) (vertex D s).val (vertex D t).val
      (vertex D (Cells.times (atoms N) ⟨d,h⟩ rfl s t)).val := by
  let r := String.bin (N := N) (x := (theta n).pt) s t
  exact ⟨((insert (D a)).val _).app (m := 0) r,
    leg_value D r s (String.fst s t h),leg_value D r t (String.snd s t h),
    leg_value D r _ (String.outside s t h)⟩

theorem covers (c : Correct D) (x y : A.X a)
    (g : (arr (C := theta n) (realize (D a))).obj 0) (u : (dom _).app g = atObj D x)
    (v : (cod _).app g = atObj D y) :
    ∃ s : Cells.Hom (atoms N) x y, Same (C := theta n) (W := site n)
      (X := realize (D a)) (Boundary.closed (site (n+1)) _) (vertex D s).val g := by
  let t : Outer.Action.Vertex (C := theta n) (realize (D a)) (atObj D x) (atObj D y) :=
    ⟨g,u.trans ((ob _).constant_zero _).symm,v.trans ((ob _).constant_zero _).symm⟩
  obtain ⟨w,r⟩ := (c (bd x y) (theta n).pt).onto t
  obtain ⟨s,p⟩ := covers_point (down D) (bd x y) w
  refine ⟨s,Outer.Action.rel_of_equal (u := vertex D s) (v := t) ?_⟩
  exact (congrArg ((realizedRoom D (bd x y)).obj (theta n).pt).cls (computes D s).symm).trans
    ((congrArg ((inclusion D (bd x y)).val (theta n).pt).components p).trans r)

end Labels
end Native
end
end WeakUnits.Cells
