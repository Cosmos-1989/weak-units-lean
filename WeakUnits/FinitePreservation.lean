module
public import WeakUnits.FiniteMapping

@[expose] public section

/-! # The morphism condition in Definition 7.1

Preserving the entire marking is equivalent to preserving the weak
units of each hom, recursively, including the current outer layer.
-/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {A : Layer S} {A' : Layer T} {h : d < w} {f : FaceMap S T}
open Labels (FamilyOf ClassOf atoms down Correct)
open Disks (globes)
namespace Tower
open Labels.Arrays (UnitMarking Admits WeakAt LayerTest IsIdentity)
open Rect.Prolong.Tables (ProductCompatible)
variable {U : Tower w A.next n} {V : Tower w A'.next n}
    {p : Step f A A'} {q : Strict p.next U V}


namespace Strict

def Preserves : {B C : Type} → {d n : Nat} → {S : Signature B d w} →
    {T : Signature C d w} → {f : FaceMap S T} → {X : Tower w S n} → {Y : Tower w T n} →
    Recursive X → Recursive Y → Strict f X Y → Prop
  | _,_,_,_,_,_,_,_,_,_,_,.last _ => True
  | _,_,_,_,_,_,_,_,_,r,s,.step p q => Keeps r s p q ∧ Preserves r.tail s.tail q

theorem preserves_iff {X : Tower w S n} {Y : Tower w T n}
    (r : Recursive X) (s : Recursive Y) (u : Strict f X Y) :
    Preserves r s u ↔ Marked u := by
  induction u with
  | last p =>
    refine ⟨fun _ _ i => Fin.elim0 i, fun _ => trivial⟩
  | step p q ih =>
    exact (and_congr_right fun _ => ih r.tail s.tail).trans (marked_iff r s).symm

end Strict
end Tower

namespace Globular.Arrow
variable {X Y : Model n}

def ofStrict (u : Tower.Strict (FaceMap.ident (initial n)) X.val Y.val)
    (e : u.Preserves X.property Y.property) : Arrow X Y :=
  pack ((Tower.Strict.preserves_iff X.property Y.property u).mp e)

theorem preserves (p : Arrow X Y) : p.read.Preserves X.property Y.property :=
  (Tower.Strict.preserves_iff X.property Y.property p.read).mpr p.marked

theorem of_read (p : Arrow X Y) : ofStrict p.read p.preserves = p :=
  Arrow.ext (read_pack _)

end Globular.Arrow
end Native
end
end WeakUnits.Cells
