module
public import WeakUnits.FibreBaseChange
public import WeakUnits.TamCancellation
public import WeakUnits.TamSpatialLifting

@[expose] public section

/-! # Testing equivalence of complete diagrams on named homs -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Theta.Positive.Rect.Tuple (induced send coords coords_square place points_square)
open Pasting.Over (component_iff)

theorem induced_iff (q : Transform S T) (k : InjectiveFibrant S) (l : InjectiveFibrant T)
    {a b : Pts S m} (e : ∀ i, (S.obj (0,(grid n).pt)).cls (a i) =
      (S.obj (0,(grid n).pt)).cls (b i)) (t) :
    HEquiv ((induced q a).val t) ↔ HEquiv ((induced q b).val t) := by
  have w := Pasting.Families.equal (E := fun _ : Fin (m+1) => S.obj (0,t))
    (fun _ => object_kan k _) (x := place S t a) (y := place S t b)
    (fun i => congrArg ((lane S 0).act ((grid n).last t)).components (e i))
  have eq (z : Pts S m) : HEquiv ((induced q z).val t) ↔
      HEquiv (Pasting.Over.map (coords S m t) (coords T m t) (coords_square q t)
        (x := place S t z) rfl) := by
    have aux (y) (p : (Theta.Positive.Rect.Tuple.atPoints q t m).app (place S t z) = y) :
        HEquiv (Pasting.Over.map (coords S m t) (coords T m t) (coords_square q t) p) ↔
        HEquiv (Pasting.Over.map (coords S m t) (coords T m t) (coords_square q t)
          (x := place S t z) rfl) := by
      subst y
      rfl
    exact aux _ (points_square q t z)
  exact (eq a).trans ((component_iff _ _ (coords_square q t)
    (Theta.Positive.Rect.Tuple.coordinates_kan k _ _)
    (Theta.Positive.Rect.Tuple.coordinates_kan l _ _) w).trans (eq b).symm)

variable {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {g : Hom Z X} {q : Transform U V}

/-- A set of representatives of the object components suffices for all
the recursive hom tests. The source of the labels need not be complete. -/
theorem Square.named (s : Square c d f q)
    (k : Fold n U) (l : Fold n V) (a : TopHoms U) (b : TopHoms V)
    (u : FibreDK g) (v : FibreDK (g.comp f)) : ∀ t, HEquiv (q.val t) := by
  induction n with
  | zero =>
    intro t
    have comp (i : Pc Z (zero 0)) :
        pcMap f (zero 0) (pcMap g (zero 0) i) = pcMap (g.comp f) (zero 0) i := by
      induction i using Quotient.inductionOn with | _ => rfl
    apply s.reflect_axis (zero _) a b
    · intro x y e
      obtain ⟨i,rfl⟩ := u.2 x
      obtain ⟨j,rfl⟩ := u.2 y
      exact congrArg (pcMap g _) (v.1 ((comp i).symm.trans (e.trans (comp j))))
    · intro y
      obtain ⟨i,rfl⟩ := v.2 y
      exact ⟨pcMap g _ i,comp i⟩
  | succ n ih =>
    apply recognize q k l
    · intro y
      obtain ⟨z,rfl⟩ := d.obj_onto y
      obtain ⟨x,e⟩ := v.1 z
      exact ⟨c.obj (g.app x),(congrArg _ (s.atObj _).symm).trans ((d.object_iff l _ _).mp e)⟩
    intro z t
    obtain ⟨r,h⟩ := Classical.skolem.mp (fun i => c.obj_onto (z i))
    have eq : c.list (m := 1) r = z := funext h
    subst z
    obtain ⟨e,w⟩ := Classical.skolem.mp (fun i => u.1 (r i))
    let vtx : Tuple _ 1 := fun i => g.app (e i)
    apply (induced_iff q k.injective l.injective (a := c.list vtx)
      (fun i => (c.object_iff k _ _).mp (w i)) t).mp
    exact (pushed_iff _ _ _ _ t).mp
      (ih (s.onCut vtx) (k.onTuple _) (l.onTuple _) (a.onTuple k _) (b.onTuple l _)
        (g := fibreNat g e) (u.2 e) (v.2 e) t)

end
end WeakUnits.Tamsamani.Coordinates
