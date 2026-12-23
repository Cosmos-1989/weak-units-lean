module
public import WeakUnits.TamSaturatedEdges

@[expose] public section

/-! # Equivalence of objects in D is detected by components of the object space -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

open Recursive.Essential (FibreDK Input Diagram detect_T comparison_span)
open Theta.Positive.Rect.Multi (truncated truncated_iff)
open Ordinary (RelFun)

open Recursive.Essential (pull label cl_eq represented reflected globular mul_restrict
  d02 d13 d012 d123 identity multiply hit_three isomorphic)
open Theta.Positive.Rect.Prolong.Full (AxisComplete identityAt side)
open Theta.Positive.Rect.Prolong.Full renaming axis → level
variable {x y : Obj A}

variable {c : Chart A S}

theorem Chart.retractClass (k : AxisComplete S) (t : Cell (D A) 3)
    (a b : (level S 0).components)
    (l : c.atLevel (pull (D A) d02 t) = (identityAt S).components a)
    (r : c.atLevel (pull (D A) d13 t) = (identityAt S).components b) :
    ∃ w, c.atLevel (pull (D A) (spineEdge 1) t) = (identityAt S).components w := by
  have u := (c.naturalLevel d02 t).symm.trans l
  have v := (c.naturalLevel d13 t).symm.trans r
  rw [c.naturalLevel]
  generalize c.atLevel t = z at u v ⊢
  have eq (d : Delta 1 3) (i j : Nat) (h : i ≤ j) (l : j ≤ 3)
      (p : (d.app 0).val = i) (q : (d.app 1).val = j) :
      along S d = side S i j h l := by
    apply congrArg (fun u => (move S u).val (grid n).pt)
    apply Arrow.ext
    intro t ht
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · exact p
    · exact q
  rw [eq d02 0 2 (by decide) (by decide) rfl rfl] at u
  rw [eq d13 1 3 (by decide) (by decide) rfl rfl] at v
  rw [eq (spineEdge 1) 1 2 (by decide) (by decide) rfl rfl]
  induction z using Quotient.inductionOn with
  | _ z =>
    have h := k.contains z
      ⟨a,u.symm.trans ((level S 1).quotient_zero ((side S 0 2 (by decide) (by decide)).app z)).symm⟩
      ⟨b,v.symm.trans ((level S 1).quotient_zero ((side S 1 3 (by decide) (by decide)).app z)).symm⟩
    obtain ⟨w,r⟩ := h
    exact ⟨w,((level S 1).quotient_zero _).symm.trans r.symm⟩

theorem Chart.outer (c : Chart A S) (h : Recursive.Essential.T (D A)) (k : AxisComplete S)
    (inner : ∀ a : Tuple A 1, (c.cut a).separates) : c.separates := by
  intro x y e
  obtain ⟨u⟩ := (isomorphic h x y).mp e
  let f : Recursive.Essential.Arrow (D A) x y := u.to
  let g : Recursive.Essential.Arrow (D A) y x := u.inv
  obtain ⟨t,p,q,r⟩ := hit_three h f g f
  have l : label (D A) (pull (D A) d02 t) = (identity h x).val :=
    (mul_restrict (reflected n) h f g t d012 (spineEdge 0) (spineEdge 1) d02
      (by decide) (by decide) (by decide) p q).trans (congrArg Subtype.val u.unit)
  have b : label (D A) (pull (D A) d13 t) = (identity h y).val :=
    (mul_restrict (reflected n) h g f t d123 (spineEdge 1) (spineEdge 2) d13
      (by decide) (by decide) (by decide) q r).trans (congrArg Subtype.val u.counit)
  obtain ⟨w,d⟩ := Chart.retractClass (c := c) k t (c.image x) (c.image y)
    ((c.label_image inner (v := pull (D A) (Delta.drop 1) x) l).trans (c.atLevel_identity x))
    ((c.label_image inner (v := pull (D A) (Delta.drop 1) y) b).trans (c.atLevel_identity y))
  exact (Chart.endpoints (c := c) (represented (globular h) g q) w d).symm

theorem Chart.complete (c : Chart X U) (k : Fold n U) : c.separates := by
  induction n with
  | zero => exact fun _ _ e => congrArg _ e
  | succ n ih =>
    exact c.outer ((detect_T _).mp (c.input k)) k.2.1 (fun a => ih (c.cut a) (k.onTuple _))

end
end WeakUnits.Tamsamani.Coordinates
