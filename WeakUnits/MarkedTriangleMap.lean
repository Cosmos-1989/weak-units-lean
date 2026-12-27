module
public import WeakUnits.MarkedRowSquares

@[expose] public section

/-! # Naturality on a triple of actual objects -/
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
open Rect.Prolong.Tables.MarkedTable (triple across mid)
variable (w : Closed h D a) (w' : Closed h D' (f.map a))

theorem triple_eq (p : Step f A A') (x y z : A.X a) :
    names p (triple x y z) = triple (p.val _ x) (p.val _ y) (p.val _ z) := by
  funext i
  change Fin 3 at i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from by omega) with rfl | rfl | rfl <;> rfl

def into (s : Names (A.X a) 2) {s' : Names (A'.X (f.map a)) 2} (l : names p s = s') :
    Transform (realize (tag D s)) (realize (tag D' s')) :=
  l ▸ send (map e s)

theorem into_side (s : Names (A.X a) 2) {s' : Names (A'.X (f.map a)) 2}
    (l : names p s = s') (u : Face 1 2) :
    HEq (((table h w).side s u).thenMap (send (arrowAt e (bd (sub s u 0) (sub s u 1)))))
      ((into e s l).thenMap ((table h w').side s' u)) := by
  subst s'
  exact heq_of_eq (square e w w' s u)

abbrev middle (x y z : A.X a) (t : (theta n).Obj) :=
  (into e (triple x y z) (triple_eq p x y z)).val t

theorem fst (x y z : A.X a) (t : (theta n).Obj) :
    (((table h w).fst x y z).val t).thenMap (component e x y t) =
      (middle e x y z t).thenMap (((table h w').fst (p.val _ x) (p.val _ y) (p.val _ z)).val t) :=
  congrArg (fun f => Transform.val f t) (eq_of_heq
    (into_side e w w' _ (triple_eq p x y z) (unitStep (0 : Fin 2))))

theorem snd (x y z : A.X a) (t : (theta n).Obj) :
    (((table h w).snd x y z).val t).thenMap (component e y z t) =
      (middle e x y z t).thenMap (((table h w').snd (p.val _ x) (p.val _ y) (p.val _ z)).val t) :=
  congrArg (fun f => Transform.val f t) (eq_of_heq
    (into_side e w w' _ (triple_eq p x y z) (unitStep (1 : Fin 2))))

theorem out (x y z : A.X a) (t : (theta n).Obj) :
    (((table h w).out x y z).val t).thenMap (component e x z t) =
      (middle e x y z t).thenMap (((table h w').out (p.val _ x) (p.val _ y) (p.val _ z)).val t) :=
  congrArg (fun f => Transform.val f t) (eq_of_heq (into_side e w w' _ (triple_eq p x y z) across))

end ChangeRows
end
end WeakUnits.Cells.Native.Labels.Arrays
