module
public import WeakUnits.NativeHomAction

@[expose] public section

/-! # Hom comparison is natural up to homotopy fixed on strict labels -/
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

abbrev realizedRoom (D : FamilyOf (n := n+1) (extend h N)) (b : A.Ends) :=
  room b (insert (D b.wall))

def inclusion (D : FamilyOf (n := n+1) (extend h N)) (b : A.Ends) :
    Transform (realize (down D b)) (realizedRoom D b) :=
  compare b _ (fun _ _ t => t)

theorem inclusion_agrees (D : FamilyOf (n := n+1) (extend h N)) (b : A.Ends) :
    (insert (down D b)).seq (arrow (site n) (inclusion D b)) =
      inner b (insert (D b.wall)) := agrees b _ _

def Correct (D : FamilyOf (n := n+1) (extend h N)) :=
  ∀ b, Pointwise (inclusion D b)

theorem fixed (x y : A.X a) :
    Realization.Fixed (down D (bd x y))
      ((inclusion D (bd x y)).thenMap (targetMap e x y))
      ((send (arrowAt (next e) (bd x y))).thenMap (inclusion D' (bd (p.val a x) (p.val a y)))) := by
  refine Realization.unique (down D (bd x y))
    (complete (bd (p.val a x) (p.val a y)) (insert (D' (f.map a))) (Realization.complete _)) ?_
  refine (congrArg (fun f => Mor.seq f (arrow (site n) (targetMap e x y)))
    (inclusion_agrees D (bd x y))).trans ((labels e x y).trans ?_)
  exact ((congrArg (fun g => Mor.seq g (arrow (site n) (inclusion D' (bd (p.val a x) (p.val a y)))))
    (Realization.natural (arrowAt (next e) (bd x y)))).trans
    (congrArg (fun g => (m.mor (bd x y)).seq g) (inclusion_agrees D' (bd (p.val a x) (p.val a y))))).symm

theorem commutes (x y : A.X a) (R : (theta n).Obj) :
    Pasting.Homotopic
      (((inclusion D (bd x y)).val R).thenMap ((targetMap e x y).val R))
      (((send (arrowAt (next e) (bd x y))).val R).thenMap
        ((inclusion D' (bd (p.val _ x) (p.val _ y))).val R)) := by
  obtain ⟨v,l,r,_⟩ := fixed e x y
  exact Realization.at_shape
    (a := (inclusion D (bd x y)).thenMap (targetMap e x y))
    (b := (send (arrowAt (next e) (bd x y))).thenMap (inclusion D' (bd (p.val a x) (p.val a y))))
    (Quotient.sound (Components.Path.step ⟨v,l,r⟩)) R

open Pasting (HEquiv)
theorem hom_criterion (c : Correct D) (c' : Correct D') (x y : A.X a) :
    Pointwise (targetMap e x y) ↔ Pointwise (send (arrowAt (next e) (bd x y))) := by
  constructor
  · intro g z
    exact HEquiv.cancel_right (c' (bd (p.val a x) (p.val a y)) z)
      (HEquiv.transport (commutes e x y z) ((c (bd x y) z).comp (g z)))
  intro g z
  exact HEquiv.cancel_left (c (bd x y) z)
    (HEquiv.transport (commutes e x y z).symm ((g z).comp (c' (bd (p.val a x) (p.val a y)) z)))

end Labels
end Native
end
end WeakUnits.Cells
