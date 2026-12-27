module
public import WeakUnits.BaseSection

@[expose] public section

/-! # Full subcategory of uncut presentations in the ordered partition diagram -/

namespace WeakUnits.Cutting
open Join CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q : E → Prop} {I B J : Thin}

namespace Partitions
variable (S : Slots E B) (R : E → E → Prop) (h : Listed E)

def uncut (b : B.Obj) : (fibre S R b).Obj :=
  fun j => Ranked.coarsest R (S.occ b j)

theorem uncut_first (b : B.Obj) : (fibre S R b).First (uncut S R b) :=
  fun _ _ => Ranked.bottom _ (Ranked.coarsest_size _ _) _

theorem push_uncut {b c : B.Obj} (e : B.le b c) :
    (push S R h e).app (uncut S R b) = uncut S R c :=
  funext fun j => Ranked.coarsest_restrict R h (S.incl e j)

def Single (p : (total S R h).Obj) := ∀ j, (p.2 j).size ≤ 1

theorem first_iff (b) (u : (fibre S R b).Obj) :
    (∀ j, (u j).size ≤ 1) ↔ uncut S R b = u := by
  constructor
  · exact fun k => funext fun j => (Ranked.coarsest_iff _).mp (k j)
  rintro rfl j
  exact Ranked.coarsest_size _ _

theorem over {b : B.Obj} (p : (total S R h).Obj) :
    (total S R h).le ⟨b,uncut S R b⟩ p ↔ B.le b p.1 := by
  refine ⟨fun ⟨e,_⟩ => e,fun e => ⟨e,?_⟩⟩
  erw [push_uncut]
  exact uncut_first S R _ _

def projection : BaseSection (total S R h) B (Single S R h) where
  project := ⟨fun p => p.1,fun k => k.choose⟩
  lift := ⟨fun b => ⟨b,uncut S R b⟩,fun e => (over S R h _).mpr e⟩
  retract _ := rfl
  adjoint _ _ := over S R h _
  image := by
    rintro ⟨b,p⟩
    exact (first_iff S R _ _).trans
      ⟨fun a => congrArg (Sigma.mk b) a,fun e => eq_of_heq (Sigma.mk.inj e).2⟩

end Partitions

end
end WeakUnits.Cutting
