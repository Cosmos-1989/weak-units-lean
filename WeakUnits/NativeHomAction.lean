module
public import WeakUnits.NativeHomComparison

@[expose] public section

/-! # Functoriality of marks and labels on every strict hom -/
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
abbrev FamilyOf (N : System S (site n)) := ∀ a, Marking (globes n) (N.space a)

def Preserves {N : System S (site n)} {L : System T (site n)}
    (m : Map f N L) (D : FamilyOf N) (E : FamilyOf L) : Prop :=
  ∀ a i t, (D a).has i t → (E (f.map a)).has i (((m.mor a).val _).app t)

def arrowAt {N : System S (site n)} {L : System T (site n)} {m : Map f N L}
    {D : FamilyOf N} {E : FamilyOf L} (e : Preserves m D E) (a) :
    Marking.Hom (D a) (E (f.map a)) := ⟨m.mor a,e a⟩

def down (D : FamilyOf (n := n+1) (extend h N)) : FamilyOf N := fun b => below b (D b.wall)

variable {D : FamilyOf (n := n+1) (extend h N)} {D' : FamilyOf (n := n+1) (extend h N')}
    (e : Preserves (n := n+1) (String.extendMap m h) D D')

theorem next (e : Preserves (n := n+1) (String.extendMap m h) D D') :
    Preserves m (down D) (down D') := by
  intro b i t u
  have g := e b.wall (Fin.succ (n := n) i) _ u
  exact (congrArg ((D' _).has _) (String.bead_map (x := (globes n).upper i) m t)).mp g

def atObj (D : FamilyOf (n := n+1) (extend h N)) {a} (x : A.X a) := point (insert (D a)) x

theorem point_natural (x : A.X a) :
    sends (C := theta n) (send (arrowAt e a)) (atObj D x) = atObj D' (p.val a x) :=
  let z := congrArg (fun r => (Mor.val r (theta (n+1)).pt).app (m := 0) (String.point N x))
    (Realization.natural (arrowAt e a))
  z.trans (congrArg (((insert (D' (f.map a))).val (theta (n+1)).pt).app (m := 0)) (String.point_map m x))

def targetMap (x y : A.X a) :=
  onHomAt (send (arrowAt e a)) (point_natural e x) (point_natural e y)

theorem labels (x y : A.X a) :
    (inner (bd x y) (insert (D a))).seq (arrow (site n) (targetMap e x y)) =
      (m.mor (bd x y)).seq (inner (bd (p.val _ x) (p.val _ y)) (insert (D' _))) := by
  apply Mor.ext
  intro r k t
  have z := congrArg (fun u => (Mor.val u (susp r)).app (m := k)
    (String.bead (N := N) (b := bd x y) (x := r) t)) (Realization.natural (arrowAt e a))
  exact Subtype.ext (z.trans (congrArg (((insert (D' _)).val (susp r)).app (m := k))
    (String.bead_map m (x := r) (b := bd x y) t)))

end Labels
end Native
end
end WeakUnits.Cells
