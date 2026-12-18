module
public import WeakUnits.HomSections
public import WeakUnits.IdentityMark

@[expose] public section

/-! # Descending fixed-endpoint identity paths to all displayed targets -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

open Outer (ob arr dom cod one)
open Unital.Change (chosen obj forget atV)
open Disks (globes)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)}

open Pasting.Degeneracy (Full)
open Outer (CompleteFamily CompleteSegal)
open Boundary (under)
variable {X : Pre (theta (n+1))} {Z : Simp} {R : Boundary (restrict (site (n+1)) X) Z}
    (v : Values (M.select G h) X)

variable {M G h v p} (ds : Display R v p) (cf : CompleteFamily R)

include cf in
theorem reflect_unit {a : B} (z : A.X a) (t : (arr (T a)).obj 0)
    (w : UnitPath (C := theta n) X (M.tip G h v z) (((ds.proj a).val _).app t)) :
    UnitPath (C := theta n) (T a) (M.pointAt G h p z) t := by
  obtain ⟨u,m,f,k⟩ := w
  let x := (theta n).pt
  let y := M.pointAt G h p z
  obtain ⟨s,l⟩ := Outer.Transport.lift_at_source (S := Support.thetaSystem n) (ds.proj a)
    cf.good (ds.full a) x u ((ob (T a)).constant y 1) ((k 0).trans (projected ds z).symm)
  refine ⟨s,?_,?_,?_⟩
  · apply (ds.full a (susp x)).mono
    exact (Pasting.Arc.natural ((ds.proj a).val _) s 0).trans
      ((congrArg (fun r => Pasting.Arc.atEnd r 0) l).trans m)
  · apply (ds.full a (susp x)).mono
    exact (Pasting.Arc.natural ((ds.proj a).val _) s 1).trans
      ((congrArg (fun r => Pasting.Arc.atEnd r 1) l).trans (f.trans
        (((ds.proj a).natural ((theta (n+1)).last (susp x)) y).trans
          (congrArg (Outer.one X).app (value_tip ds a z))).symm))
  intro j
  apply (ds.full a (pt (theta n))).mono
  exact ((ds.proj a).natural (Strings.vertex (susp x) j.val (Nat.le_of_lt_succ j.isLt)) _).trans
    ((congrArg (atV X (susp x) j).app l).trans ((k j).trans (projected ds z).symm))

variable {L : Layer A.next} (N : Mark M.inside L) (hi : i.val = d)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    (o : M.Full G h N v w R) {r : Parallel L}
    (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a))

include ds cf o in
theorem represents (test : (M.compare G h N v w R hi o).Detects r)
    (mk : ∀ a (x : A.X a) (t : Cells.Hom L x x), Acts L i hi r t →
      (D a).has (0 : Fin (n+1)) (M.loopGrid G h x ⟨_,w t⟩)) :
    M.RepresentsUnits G h p D := by
  intro a x
  let c := M.compare G h N v w R hi o
  obtain ⟨t,e⟩ := c.find x
  refine ⟨⟨N.val t,w t⟩,mk a x t ((c.acts (cf.good.spinal _) test x t).mpr e),?_⟩
  apply reflect_unit ds cf
  exact (congrArg (UnitPath X (M.tip G h v x))
    (ds.agree a _ (M.loopGrid G h x ⟨N.val t,w t⟩))).mpr
      (unitPath_of_same (E := R) (cf.good.endpoints _) e)

end Mark
end
end Family
end WeakUnits.Cells
