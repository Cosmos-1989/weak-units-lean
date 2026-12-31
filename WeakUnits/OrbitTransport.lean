module
public import WeakUnits.OrbitNames

@[expose] public section

/-! # A choice-free change of coordinates for histories in one orbit -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders Marked Cutting
variable {P : Rules} {Z : Three P} {I : Type}
variable {l k m : Steps3 Z}
def Carries (l k : List (Action Z)) (f : Fin l.length → Fin k.length) :=
  ∀ w m, tracks l w m → tracks k (w.map f) m

variable {f : Fin l.length → Fin k.length}

theorem carries_iff (h : orbit l k) :
    Carries l k f ↔ Relabels (orbitEvents l) (basedOn h) f := by
  unfold Carries Relabels
  rw [based_run h,tracks_eq l]

theorem unique_names (h : orbit l k) :
    ∃ f, Carries l k f ∧ ∀ g, Carries l k g → g = f := by
  obtain ⟨f,r⟩ := change_names (orbitEvents l) (basedOn h)
  exact ⟨f,(carries_iff h).mpr r,fun _ s => Relabels.unique ((carries_iff h).mp s) r⟩

theorem Carries.reverse (t : Carries l k f) :
    ∃ g, Carries k l g ∧ (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j := by
  have r : tracks l (List.finRange l.length) l :=
    tracks_iff.mpr ⟨number l,.refl _,plain_number _,labels_number _⟩
  obtain ⟨u,p,d,_⟩ := tracks_iff.mp (t _ _ r)
  have e := p.forget
  rw [plain_number,d] at e
  have h := orbit_iff.mpr e.symm
  obtain ⟨g,q,b,c⟩ := Relabels.inverse ((carries_iff h).mp t)
  refine ⟨g,?_,b,c⟩
  unfold Carries
  rw [tracks_eq l,← based_run h]
  exact fun _ _ => q

theorem Carries.order (h : orbit l k) (t : Carries l k f) (i j : Fin l.length) :
    earlier k (f i) (f j) ↔ earlier l i j := by
  rw [← based_order h,earlier_iff]
  exact (Relabels.frame ((carries_iff h).mp t)).order i j

end WeakUnits.Rewriting.Syntax
