module
public import WeakUnits.RealizeComposition
public import WeakUnits.FixedLower

@[expose] public section

/-! # Matching all panels of a reconstructed enrichment with their original labels -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

open ArrowFibre
variable {P : Tests V n} {E : Interval.Enriched (theta n)}

namespace HomFamily
variable (M : HomFamily P E) {a b c d : E.Obj}

variable (h : P.Dense)

def project : Interval.Enriched.Functor (P.columns (M.category h)) E where
  obj a := a
  hom := {
    app := fun s => (M.showAt s.val).val
    natural := fun f s => congrArg Subtype.val (M.restrict f s.val) }
  src s := (M.showAt s.val).property.1
  dst s := (M.showAt s.val).property.2
  unit a := congrArg Subtype.val (M.show_id h _ a)
  mul := by
    rintro x ⟨a,b,f⟩ ⟨b',c,g⟩ e
    change b = b' at e; cases e
    exact (congrArg (fun s : P.Column (M.category h) x => (M.showAt s.val).val)
      (P.combine_col _ f g)).trans (congrArg Subtype.val (M.show_mul h f g))

def liftArrow (s : E.hom.obj x) : P.Column (M.category h) x :=
  P.col (M.category h) (a := E.src s) (b := E.dst s) (M.name ⟨s,rfl,rfl⟩)

theorem lift_val (s : (fibre E a b).obj x) :
    M.liftArrow h s.val = P.col (M.category h) (a := a) (b := b) (M.name s) := by
  rcases s with ⟨s,p,q⟩
  cases p; cases q; rfl

theorem lift_project (s : P.Column (M.category h) x) :
    M.liftArrow h ((M.project h).hom.app s) = s := by
  refine (M.lift_val h (M.showAt s.val)).trans ?_
  exact congrArg (P.col (M.category h)) (M.name_show s.val)

theorem project_lift (s : E.hom.obj x) : (M.project h).hom.app (M.liftArrow h s) = s :=
  congrArg Subtype.val (M.show_name (a := E.src s) (b := E.dst s) ⟨s,rfl,rfl⟩)

def liftPanel {R : Shape (theta n)} (s : E.Panel R) : (P.columns (M.category h)).Panel R where
  obj := s.obj
  col i := M.liftArrow h (s.col i)
  src := s.src
  dst := s.dst

def isoNerve : SetIso (P.columns (M.category h)).nerve E.nerve :=
  SetIso.ofBijective (M.project h).nerve
    (fun R _ _ p => Interval.Enriched.Panel.ext
      (fun i hi => congrArg (fun s : E.Panel R => Interval.Enriched.Panel.obj s i hi) p)
      (fun i => (M.lift_project h _).symm.trans
        ((congrArg (M.liftArrow h) (congrArg (fun s : E.Panel R => Interval.Enriched.Panel.col s i) p)).trans
          (M.lift_project h _))))
    (fun _ s => ⟨M.liftPanel h s,Interval.Enriched.Panel.ext (fun _ _ => rfl)
      (fun _ => M.project_lift h _)⟩)

end HomFamily
end
end WeakUnits.StrictTower
