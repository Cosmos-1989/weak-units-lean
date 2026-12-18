module
public import WeakUnits.HomDisplay

@[expose] public section

/-! # Restricting display maps to the successive hom fibres -/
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

def homSection (e : A.Ends) :
    Transform (M.nextT G h v e) (under (T e.wall)) where
  val x :=
    { app := fun t => (lift_hom ds cf e x t).choose
      natural := by
        intro m n u t
        apply (ds.full e.wall (susp x)).mono
        exact (lift_hom ds cf e x _).choose_spec.trans
          ((((ds.proj e.wall).val (susp x)).natural u _).trans
            (congrArg ((X.obj (susp x)).act u) (lift_hom ds cf e x t).choose_spec)).symm }
  natural := by
    intro x y m f t
    apply (ds.full e.wall (susp x)).mono
    exact (lift_hom ds cf e x _).choose_spec.trans
      (((ds.proj e.wall).natural (up f) _).trans
        (congrArg (X.act (up f)).app (lift_hom ds cf e y t).choose_spec)).symm

theorem homSection_eq (e : A.Ends) (x : (theta n).Obj) {r : Nat}
    (t : ((M.nextT G h v e).obj x).obj r) :
    ((ds.proj e.wall).val (susp x)).app (((homSection ds cf e).val x).app t) = t.val :=
  (lift_hom ds cf e x t).choose_spec

theorem projected {a : B} (z : A.X a) {r : Nat} :
    ((ds.proj a).val (pt (theta n))).app ((ob (T a)).constant (M.pointAt G h p z) r) =
      (ob X).constant (M.tip G h v z) r :=
  (((ds.proj a).val _).natural (Pasting.Arrow.drop r) _).trans
    (congrArg (fun y => (ob X).constant y r) (value_tip ds a z))

def fibres : M.Fibres G h p (M.nextMap G h v) where
  view := homSection ds cf
  fits := by
    intro e x r t
    constructor
    · apply (ds.full e.wall (pt (theta n))).mono
      exact ((ds.proj e.wall).natural (Strings.source x) _).trans
        ((congrArg (X.act (Strings.source x)).app (homSection_eq ds cf e x t)).trans
          (t.property.1.trans (projected ds e.src).symm))
    apply (ds.full e.wall (pt (theta n))).mono
    exact ((ds.proj e.wall).natural (Strings.target x) _).trans
      ((congrArg (X.act (Strings.target x)).app (homSection_eq ds cf e x t)).trans
        (t.property.2.trans (projected ds e.tgt).symm))
  one e x _ t u k := Subtype.ext ((homSection_eq ds cf e x t).symm.trans
    ((congrArg ((ds.proj e.wall).val _).app k).trans (homSection_eq ds cf e x u)))
  onto := by
    intro e x r t a
    let u : ((M.nextT G h v e).obj x).obj r :=
      ⟨((ds.proj e.wall).val _).app t,
       ((ds.proj e.wall).natural (Strings.source x) t).symm.trans
        ((congrArg ((ds.proj e.wall).val _).app a.1).trans (projected ds e.src)),
       ((ds.proj e.wall).natural (Strings.target x) t).symm.trans
        ((congrArg ((ds.proj e.wall).val _).app a.2).trans (projected ds e.tgt))⟩
    exact ⟨u,(ds.full e.wall _).mono _ (homSection_eq ds cf e x u)⟩
  agree := by
    intro e x r t
    apply (ds.full e.wall (susp x)).mono
    exact (homSection_eq ds cf e x _).trans
      (ds.agreement _ _ (M.suspendGrid G h e t)).symm

end Mark
end
end Family
end WeakUnits.Cells
