module
public import WeakUnits.NativeBead
public import WeakUnits.NativeRealization
public import WeakUnits.DenseLabels
public import WeakUnits.SpecifiedHoms
public import WeakUnits.FullReflection

@[expose] public section

/-! # The canonical hom labelling of any marked positive nerve -/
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
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj} {k : Nat}
    (p : Mor ((extend h N).space a) (restrict (site (n+1)) T))

def point (u : A.X a) : (ob (C := theta n) T).obj 0 :=
  (p.val _).app (String.point N u)

theorem constant (u : A.X a) (k : Nat) :
    (p.val (theta (n+1)).pt).app (m := k) (String.point N u) = (ob T).constant (point p u) k :=
  (p.val _).natural (Pasting.Arrow.drop k) (String.point N u)

variable (b : A.Ends)
    (q : Mor ((extend h N).space b.wall) (restrict (site (n+1)) T))

abbrev room := hom (C := theta n) T (point q b.src) (point q b.tgt)

def cell (t : (N.atShape R).X b) (k : Nat) : ((room b q).obj R).obj k :=
  ⟨(q.val (susp R)).app (String.bead (N := N) t),
    (q.natural (Strings.source R) (vertex_mem (site n) _ _) (String.bead (N := N) t)).symm.trans
      ((congrArg ((q.val _).app (m := k)) (String.source h t)).trans (constant q _ k)),
    (q.natural (Strings.target R) (vertex_mem (site n) _ _) (String.bead (N := N) t)).symm.trans
      ((congrArg ((q.val _).app (m := k)) (String.target h t)).trans (constant q _ k))⟩

def inner : Mor (N.space b) (restrict (site n) (room b q)) where
  val _ := ⟨fun t => cell b q t _,fun v t => Subtype.ext ((q.val _).natural v (String.bead (N := N) t))⟩
  natural g a t := Subtype.ext ((congrArg ((q.val (susp _)).app) (String.up h t g a).symm).trans
    (q.natural (Strings.up g) (up_mem a) (String.bead (N := N) t)))

theorem complete (k : CompleteSegal T) : CompleteSegal (room b q) :=
  k.family.hom rfl

theorem dense (D : Marking (globes (n+1)) ((extend h N).space a)) :
    Outer.DK.Dense (X := realize D) (C := theta n) (point (insert D)) := by
  intro y
  obtain ⟨x,m⟩ := ObjectPart.essential D y
  let v : String N a (pt (theta n)) := x
  exact ⟨v.node 0 (Nat.le_refl _), (congrArg (fun t => (ob (realize D)).cls
    (((insert D).val _).app t)) (String.point_empty v)).trans m⟩

end Labels
end Native
end
end WeakUnits.Cells
