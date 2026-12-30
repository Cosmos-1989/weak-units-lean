module
public import WeakUnits.RowSpineLimit

@[expose] public section

/-! # Pulling the incidence limit back to strict arrows using the marked nerve -/
namespace WeakUnits.Cells.Native.ModelFor.Spine
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (Names Face sub)
open Row (ord)
open Labels.Arrays (admissible)
open Unital.Blocks (pick)
open Unital.Extension.Pin (unitStep)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} {a : B} {s t : (theta n).Obj}
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (face diagram marks)
variable {X : Model (n+1)} {l : Nat}
open ModelFor.Horizontal (atLevel alongFace)
variable {U : Model n}
def asLeg (p : Arrow U (atLevel X m)) : Leg (Decoding.weakUnits U) X m :=
  read (own U) (diagram X m) p

theorem asLeg_inj {p q : Arrow U (atLevel X m)} (e : asLeg p = asLeg q) : p = q :=
  read_inj (own U) (diagram X m) e

theorem asLeg_face (p : Arrow U (atLevel X m)) (u : Face l m) :
    asLeg (p.seq (alongFace X u)) = (asLeg p).seq (face X u) :=
  (read_comp (own U) (diagram X m) (diagram X l) p (alongFace X u)).trans
    (congrArg (Marking.Hom.seq (asLeg p)) (read_map (diagram X m) (diagram X l) (face X u)))

variable (v : Fin (m+1) → Arrow U (atLevel X 0)) (e : Fin m → Arrow U (atLevel X 1))
    (a₀ : ∀ i, (e i).seq (alongFace X (pick (0 : Fin 2))) = v i.castSucc)
    (a₁ : ∀ i, (e i).seq (alongFace X (pick (1 : Fin 2))) = v i.succ)

def labels : Leg (Decoding.weakUnits U) X m :=
  assemble (fun i => asLeg (v i)) (fun i => asLeg (e i))
    (fun i => (asLeg_face (e i) (pick (0 : Fin 2))).symm.trans (congrArg asLeg (a₀ i)))
    (fun i => (asLeg_face (e i) (pick (1 : Fin 2))).symm.trans (congrArg asLeg (a₁ i)))

def strict : Arrow U (atLevel X m) := map (own U) (diagram X m) (labels v e a₀ a₁)

include a₀ a₁

theorem decoded : asLeg (strict v e a₀ a₁) = labels v e a₀ a₁ :=
  read_map (own U) (diagram X m) _

end
end WeakUnits.Cells.Native.ModelFor.Spine
