module
public import WeakUnits.SubdivisionModel
public import WeakUnits.ThinIso

@[expose] public section

/-! # Actual fibres of the principal arrow on nondegenerate labels -/
namespace WeakUnits.Theta
open Site Collapse CutMaps
variable {n : Nat} {N : SetPre (theta n)} {r : N.obj (topGlobe n).obj}

structure Fibre (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) where
  shape : (theta n).Obj
  label : N.obj shape
  nd : Nondegenerate (Support.thetaSystem n) N label
  over : total (X := N) label = r

namespace Fibre
variable {p q : Fibre N r}

theorem ext (h : (⟨p.shape,p.label⟩ : Σ x, N.obj x) = ⟨q.shape,q.label⟩) : p = q := by
  cases p; cases q; cases h; rfl

def Refines (p q : Fibre N r) :=
  ∃ f : (theta n).hom p.shape q.shape, (Support.thetaSystem n).active f ∧ N.res f q.label = p.label

def all (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) : Thin where
  Obj := Fibre N r
  le := Refines
  refl p := ⟨_,(Support.thetaSystem n).active_id _,N.ident _⟩
  trans := by
    rintro p q t ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,(Support.thetaSystem n).active_mul h k,
      (N.comp f g t.label).symm.trans ((congrArg (N.res f) d).trans e)⟩

def Rigid (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) :=
  ∀ p q : Fibre N r, ∀ f g : (theta n).hom p.shape q.shape,
    (Support.thetaSystem n).active f → (Support.thetaSystem n).active g →
      N.res f q.label = p.label → N.res g q.label = p.label → f = g

def Proper (p : Fibre N r) := ¬ (Support.thetaSystem n).globe p.shape

def proper (N : SetPre (theta n)) (r : N.obj (topGlobe n).obj) : Thin where
  Obj := {p : Fibre N r // p.Proper}
  le p q := p.val.Refines q.val
  refl p := (all N r).refl p.val
  trans := fun {_ _ _} h k => (all N r).trans h k

variable {A : Part N} (W : Weights A) (fresh : ¬ A.has r)

include fresh in
theorem outside (p : Fibre N r) : W.principal.over r p.label := by
  refine ⟨fun h => fresh ?_,p.over⟩
  rw [← p.over]
  exact A.stable _ h

include W fresh in
theorem active {f : (theta n).hom p.shape q.shape} (e : N.res f q.label = p.label) :
    (Support.thetaSystem n).active f := by
  apply Classical.byContradiction
  intro u
  have l := (W.principal.boundary _ (q.outside W fresh) q.nd f).2 u
  exact (W.principal.fresh _).2 (show W.principal.over r (N.res f q.label) from
    e.symm ▸ (p.outside W fresh)) l

def model (W : Weights A) (fresh : ¬ A.has r) (rig : Rigid N r)
    (pres : ∀ p : Fibre N r, Preserves (X := N) (Support.thetaSystem n) p.label)
    {I : Thin} (F : OrderIso I (proper N r)) : Subdivisions A r I where
  src i := ((F.to i).val : Fibre N r).shape
  label i := ((F.to i).val : Fibre N r).label
  over i := ((F.to i).val : Fibre N r).over
  proper i := (F.to i).property
  nd i := ((F.to i).val : Fibre N r).nd
  cover := by
    intro x s _ h nd g
    obtain ⟨i,e⟩ := F.onto ⟨⟨x,s,nd,h⟩,g⟩
    exact ⟨i,by rw [e]⟩
  refines i j := by
    refine (F.reflect i j).trans ⟨fun ⟨f,_,e⟩ => ⟨f,e⟩,?_⟩
    rintro ⟨f,e⟩
    exact ⟨f,active W fresh (p := (F.to i).val) (q := (F.to j).val) e,e⟩
  unique i j d e h k := rig _ _ d e
    (active W fresh (p := (F.to i).val) (q := (F.to j).val) h)
    (active W fresh (p := (F.to i).val) (q := (F.to j).val) k) h k
  cells i {_} f _ h := pres _ f h

end Fibre
end WeakUnits.Theta
