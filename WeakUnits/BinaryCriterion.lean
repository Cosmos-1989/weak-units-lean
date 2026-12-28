module
public import WeakUnits.BinaryRestrictions
public import WeakUnits.BinarySets

@[expose] public section

variable {width : Nat}

/-! # The binary Dwyer–Kan test at arbitrary depth -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}
open NamedColumn (V Column Chart)
variable {R : Type} {U : Signature R d width} {Z : Layer U} {K : System Z.next (site n)}
    {F : FamilyOf (n := n+1) (extend h K)} {z : R}

namespace Binary
open Assembly (pairMarks)

structure Admissible (D : FamilyOf (n := n+1) (extend h N)) (a : B)
    (E : FamilyOf (n := n+1) (extend h N')) (b : C)
    (F : FamilyOf (n := n+1) (extend h K)) : Prop where
  left : Correct D
  right : Correct E
  target : Correct F
  compatible : Selector.Compatible (D a) (E b)
  hom : ∀ x x' y y', Selector.Compatible (down D (bd (a := a) x x')) (down E (bd (a := b) y y'))

variable {w : Op (n := n+1) (extend h N) a (extend h N') b (extend h K) z}
    (r : Rules w) {f : Marking.Hom (pairMarks (D a) (E b)) (F z)} (c : Computes f w)
    (x x' : A.X a) (y y' : A'.X b)

def Realizable {M : System S (site n)} {L : System T (site n)} {P : System U (site n)}
    (D : FamilyOf M) (E : FamilyOf L) (F : FamilyOf P) (w : Op M a L b P z) :=
  ∃ f : Marking.Hom (pairMarks (D a) (E b)) (F z), Computes f w

include c in
theorem Rules.criterion (g : Admissible D a E b F) :
    Pointwise (send f) ↔ (∀ t, ∃ x y, Related F z (r.obj x y) t) ∧
      ∀ x x' y y', Effective (down D) (down E) (down F) (r.hom x x' y y') := by
  have e := (pairedChart g.left g.right a b g.compatible g.hom).criterion (chart g.target z) f
    (fun i => r.obj i.1 i.2) (fun i j => r.onHom c i.1 j.1 i.2 j.2)
    (fun i => (c _ _ _).trans (r.atObj _ _)) (fun i j =>
      discrete_edges (D := D) (E := E) (F := F) (f := f)
        (g := r.onHom c i.1 j.1 i.2 j.2) (r.edges c i.1 j.1 i.2 j.2))
  have k (x x' y y') : Computes (r.onHom c x x' y y') (r.hom x x' y y') := fun _ _ _ => rfl
  refine e.trans ⟨fun ⟨v,l⟩ => ⟨?_,fun x x' y y' => (k x x' y y').iff.mp
      (l (x,y) (x',y'))⟩,fun ⟨v,l⟩ => ⟨?_,fun i j =>
        (k _ _ _ _).iff.mpr (l i.1 j.1 i.2 j.2)⟩⟩
  · intro t
    obtain ⟨⟨x,y⟩,p⟩ := v t
    exact ⟨x,y,p⟩
  · intro t
    obtain ⟨x,y,p⟩ := v t
    exact ⟨(x,y),p⟩

theorem Rules.step (g : Admissible D a E b F) (p : Realizable D E F w) :
    Effective D E F w ↔ (∀ t, ∃ x y, Related F z (r.obj x y) t) ∧
      ∀ x x' y y', Effective (down D) (down E) (down F) (r.hom x x' y y') := by
  obtain ⟨f,l⟩ := p
  exact l.iff.symm.trans (r.criterion l g)

theorem Rules.descend (p : Realizable D E F w) :
    Realizable (down D) (down E) (down F) (r.hom x x' y y') := by
  obtain ⟨f,l⟩ := p
  exact ⟨r.onHom l x x' y y',fun _ _ _ => rfl⟩

end Binary

end Native.Labels
end
end WeakUnits.Cells
