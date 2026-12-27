module
public import WeakUnits.NativeCompositionLaw
public import WeakUnits.TranslationTransport

@[expose] public section

/-! # The two translation identities at arbitrary shapes -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b : B}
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
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Rect.Prolong.Tables.MarkedTable (triple across mid)
open Rect.Prolong.Tables (oneLink)
open Outer.Action (pairs project inputs fromLeft fromRight multiply Witness)
variable (U) (w : Closed h (down U) a)

open Outer.Action (Computes)
open Pasting (HEquiv Homotopic)

open Outer.Action (leftBase leftOutput rightBase rightOutput left right keep)
open Pasting.Translation (hold through flip exchange)
open Pasting.Coordinates (joint)
open Rect.Prolong.Tables.MarkedTable (liftUnit)
variable {U} (c : Correct U) (p : Cells.Hom (atoms N) x x) (s : IsIdentity U a x p)

def fixedVertex (U : FamilyOf (n := n+1) (extend h N)) (p : Cells.Hom (atoms N) x x) :
    Outer.Action.Vertex (C := theta n) (realize (U a)) (atObj U x) (atObj U x) :=
  vertex U (b := bd x x) p

include c s

theorem triangle_identities (y : A.X a) :
    Outer.Action.IsIdentity (leftBase (fixedVertex U p) (atObj U y)) (leftOutput (fixedVertex U p) (atObj U y)) ∧
    Outer.Action.IsIdentity (rightBase (atObj U y) (fixedVertex U p)) (rightOutput (atObj U y) (fixedVertex U p)) :=
  (comparison U c a).translations_are_identities (J := Support.thetaSystem n)
    (a := ()) (x := (show (Slice.nodes A a).X () from x))
    (Boundary.good (Realization.complete (U a)).fibrant (site (n+1)))
    (detects U c a) p s (atObj U y)

theorem operates_left (y : A.X a)
    {m : Transform (tips U x x y) (realizedRoom U (bd x y))} (g : Computes m) (t : (theta n).Obj) :
    Homotopic ((joint ((left (fixedVertex U p) (atObj U y)).val t) (Pasting.identity _)).thenMap (m.val t))
      (Pasting.identity _) :=
  Realization.at_shape (g.identity
    (complete (bd x y) (Realization.insert (U a)) (Realization.complete _)).fibrant.injective
    (left (fixedVertex U p) (atObj U y)) (keep _) (triangle_identities c p s y).1) t

theorem operates_right (y : A.X a)
    {m : Transform (tips U y x x) (realizedRoom U (bd y x))} (g : Computes m) (t : (theta n).Obj) :
    Homotopic ((joint (Pasting.identity _) ((right (atObj U y) (fixedVertex U p)).val t)).thenMap (m.val t))
      (Pasting.identity _) :=
  Realization.at_shape (g.identity
    (complete (bd y x) (Realization.insert (U a)) (Realization.complete _)).fibrant.injective
    (keep _) (right (atObj U y) (fixedVertex U p)) (triangle_identities c p s y).2) t

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
