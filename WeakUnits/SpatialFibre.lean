module
public import WeakUnits.ActiveFibre
public import WeakUnits.GlobeReading
public import WeakUnits.SpaceGrothendieck

@[expose] public section

/-! # The event diagram for a fixed legal three-arrow -/
namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Enriched Boundary Stack Strict3 CutMaps
variable {P : Rules} {Z : Three P} {C : Computad Z} {r : C.Globe₃}

abbrev SpatialFibre (r : C.Globe₃) := Fibre C.nerve₃ r

namespace SpatialFibre

abbrev view (p : SpatialFibre r) : C.Face₃ p.shape := p.label

theorem info (p : SpatialFibre r) :
    (view p).src = r.src ∧ (view p).sheet.principal = r.principal.val :=
  ((view p).criterion r).mp p.over

noncomputable def erase (p : SpatialFibre r) : Spatial r.principal.val :=
  let pos := space_positive.mp
    ((Based.nondegenerate (thetaClosed 2) (p := view p)).mp p.nd)
  ⟨p.shape,(view p).sheet,(info p).2,pos⟩

theorem rigid (r : C.Globe₃) : Fibre.Rigid C.nerve₃ r := by
  intro p q f g u v h k
  exact Spatial.unique (p := erase p) (q := erase q) u v
    (congrArg Based.data h) (congrArg Based.data k)

theorem relation (p q : SpatialFibre r) :
    p.Refines q ↔ (erase p).Refines (erase q) := by
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨f,h,congrArg Based.data k⟩
  rintro ⟨f,h,k⟩
  exact ⟨f,h,(Based.active_eq (p := view p) (q := view q) (f := f) h.1
    ((info q).1.trans (info p).1.symm)).mpr k⟩

theorem injective : Function.Injective (erase (r := r)) := by
  intro p q e
  have t : (⟨p.shape,(view p).sheet⟩ : Σ X : Roof, (strict Z).Sheet X) = ⟨q.shape,(view q).sheet⟩ :=
    congrArg (fun u : Spatial r.principal.val => (⟨u.shape,u.label⟩ : Σ X, (strict Z).Sheet X)) e
  have s := (info p).1.trans (info q).1.symm
  rcases p with ⟨X,a,u,h⟩
  rcases q with ⟨Y,b,v,k⟩
  obtain ⟨rfl,z⟩ := Sigma.mk.inj t
  have g : a = b := Based.same (eq_of_heq z) 0 (Nat.zero_le _) s
  cases g
  rfl

theorem onto (u : Spatial r.principal.val) : ∃ p : SpatialFibre r, erase p = u := by
  obtain ⟨p,e,h,_⟩ := lift₃ r.principal u.label u.total
  have nd : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := u.shape) p := by
    apply (Based.nondegenerate (thetaClosed 2) (p := p)).mpr
    change Nondegenerate (Support.thetaSystem 3) (spatialNerve Z) (x := u.shape) p.sheet
    rw [e]
    exact space_positive.mpr u.pos
  refine ⟨⟨u.shape,p,nd,(p.criterion r).mpr ⟨h,by rw [e]; exact u.total⟩⟩,?_⟩
  exact Strict3.Presentation.ext (congrArg (Sigma.mk u.shape) e)

noncomputable def forget (r : C.Globe₃) :
    OrderIso (Fibre.all C.nerve₃ r) (Strict3.Presentation.all (strict Z) r.principal.val) :=
  ⟨erase,relation,injective,onto⟩

noncomputable def iso (r : C.Globe₃) :
    OrderIso (Fibre.all C.nerve₃ r) (spaceAssembly r.principal.val).Bundle :=
  (forget r).trans (spaceGrothendieck _)

end SpatialFibre
end WeakUnits.Rewriting.Computad
