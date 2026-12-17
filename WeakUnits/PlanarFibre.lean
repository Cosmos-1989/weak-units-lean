module
public import WeakUnits.ActiveFibre
public import WeakUnits.GlobeReading
public import WeakUnits.PlaneGrothendieck

@[expose] public section

/-! # The event diagram for a fixed legal two-arrow -/
namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Enriched Boundary Stack Strict3 CutMaps
variable {P : Rules} {Z : Three P} {C : Computad Z} {r : C.Globe₂}

abbrev PlanarFibre (r : C.Globe₂) := Fibre C.nerve₂ r

namespace PlanarFibre

abbrev view (p : PlanarFibre r) : C.Face₂ p.shape := p.label

theorem info (p : PlanarFibre r) :
    (view p).src = r.src ∧ (view p).panel.base.total = r.principal.val :=
  ((view p).criterion r).mp p.over

noncomputable def erase (p : PlanarFibre r) : Over (free P).stack r.principal.val :=
  let pos := (Label.reduced (planeLength P).directed (p := (view p).panel)).mp
    ((Based.nondegenerate (thetaClosed 1) (p := view p)).mp p.nd)
  ⟨p.shape,(view p).panel,(info p).2,pos.1,pos.2⟩

theorem rigid (r : C.Globe₂) : Fibre.Rigid C.nerve₂ r := by
  intro p q f g u v h k
  exact Over.unique (planeGrid P) (p := erase p) (q := erase q) u v
    (congrArg Based.data h) (congrArg Based.data k)

theorem relation (p q : PlanarFibre r) :
    p.Refines q ↔ (erase p).Refines (erase q) := by
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨f,h,congrArg Based.data k⟩
  rintro ⟨f,h,k⟩
  exact ⟨f,h,(Based.active_eq (p := view p) (q := view q) (f := f) h.1
    ((info q).1.trans (info p).1.symm)).mpr k⟩

theorem injective : Function.Injective (erase (r := r)) := by
  intro p q e
  have t : (⟨p.shape,(view p).panel⟩ : Σ X : Stack.Board, Label (free P).stack X) = ⟨q.shape,(view q).panel⟩ :=
    congrArg (fun u : Over (free P).stack r.principal.val => (⟨u.shape,u.label⟩ : Σ X, Label (free P).stack X)) e
  have s := (info p).1.trans (info q).1.symm
  rcases p with ⟨X,a,u,h⟩
  rcases q with ⟨Y,b,v,k⟩
  obtain ⟨rfl,z⟩ := Sigma.mk.inj t
  have g : a = b := Based.same (eq_of_heq z) 0 (Nat.zero_le _) s
  cases g
  rfl

theorem onto (u : Over (free P).stack r.principal.val) : ∃ p : PlanarFibre r, erase p = u := by
  obtain ⟨p,e,h,_⟩ := lift₂ r.principal u.label u.total
  have nd : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := u.shape) p := by
    apply (Based.nondegenerate (thetaClosed 1) (p := p)).mpr
    change Nondegenerate (Support.thetaSystem 2) (planeNerve P) (x := u.shape) p.panel
    rw [e]
    exact (Label.reduced (planeLength P).directed).mpr ⟨u.basePos,u.live⟩
  refine ⟨⟨u.shape,p,nd,(p.criterion r).mpr ⟨h,by rw [e]; exact u.total⟩⟩,?_⟩
  exact Stack.Over.ext (congrArg (Sigma.mk u.shape) e)

noncomputable def forget (r : C.Globe₂) :
    OrderIso (Fibre.all C.nerve₂ r) (Stack.Over.all (free P).stack r.principal.val) :=
  ⟨erase,relation,injective,onto⟩

noncomputable def iso (r : C.Globe₂) :
    OrderIso (Fibre.all C.nerve₂ r) (planeAssembly r.principal.val).Bundle :=
  (forget r).trans (planeGrothendieck _)

end PlanarFibre
end WeakUnits.Rewriting.Computad
