module
public import WeakUnits.LiftedCoreDescent

@[expose] public section

/-! # Lowering exactly the specified generators presents the quotient against arbitrary strict Segal targets -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {p : (theta n).hom x y} {a b : X.obj x}

theorem determined (h : Respects (yo y) X p a) (k : Respects (yo y) X p b)
    (hp : Split p)
    (live : ∀ {g} (f : (theta n).hom g x),
      (Support.thetaSystem n).globe g → (Support.thetaSystem n).inert f →
      (Support.thetaSystem n).inert ((theta n).mul f p) → X.res f a = X.res f b)
    (f : (theta n).hom g x) (hg : (Support.thetaSystem n).globe g)
    (hf : (Support.thetaSystem n).inert f) : X.res f a = X.res f b := by
  induction d : (Support.thetaSystem n).size g using Nat.strongRecOn generalizing g with
  | ind d ih =>
    rcases dichotomy p hp f hg hf with e|e
    · exact live f hg hf e
    have u := h f hg hf e
    have v := k f hg hf e
    obtain ⟨t,q,i,r,l,m⟩ := disk_drop hg (Nat.lt_of_le_of_lt (Nat.zero_le _) u)
    obtain ⟨s,w⟩ := collapse_test u hg (d := q) ⟨i,m⟩ r
    obtain ⟨s',w'⟩ := collapse_test v hg (d := q) ⟨i,m⟩ r
    have rel := ih ((Support.thetaSystem n).size t) (by omega)
      ((theta n).mul i f) ((Support.thetaSystem n).subglobe l hg)
        ((Support.thetaSystem n).inert_mul l hf) rfl
    rw [← X.comp,← X.comp,← w,← w',X.comp,X.comp,m,X.ident,X.ident] at rel
    rw [← w,← w',rel]

theorem injective (hp : Split p) (X : SetPre (theta n)) :
    Function.Injective (X.res p) := by
  obtain ⟨s,h⟩ := hp
  intro a b e
  have k := congrArg (X.res s) e
  rwa [X.comp,X.comp,h,X.ident,X.ident] at k

def Factors (p : (theta n).hom x y) (X : SetPre (theta n)) (a : X.obj x) :=
  ∃ b, X.res p b = a ∧ ∀ c, X.res p c = a → c = b

theorem unique (hp : Split p) {c : X.obj y} (e : X.res p c = a) : Factors p X a :=
  ⟨c,e,fun _ h => injective hp X (h.trans e.symm)⟩

theorem imposed_by_factor (e : Factors p X a) : Respects (yo y) X p a := by
  obtain ⟨c,rfl,_⟩ := e
  exact imposed p c

theorem strict_quotient (hp : Split p) (k : StrictSegal (Support.thetaSystem n) X) :
    Respects (yo y) X p a ↔ Factors p X a := by
  refine ⟨fun h => ?_,imposed_by_factor⟩
  obtain ⟨c,l⟩ := build hp h k
  exact unique hp (c := c) (Expansion.Core.eq k (determined (imposed p c) h hp l))

theorem effective_quotient (hp : Split p) (k : Effective X) :
    Respects (yo y) X p a ↔ Factors p X a := by
  refine ⟨fun h => ?_,imposed_by_factor⟩
  obtain ⟨w,q,b,_,hb,_,rfl,_⟩ := k.classification a
  obtain ⟨r,rfl⟩ := recover hp (trans h (reflected q ((k.composites b).mp hb)))
  exact unique hp (X.comp p r b)

end Quotients
end
end WeakUnits.Theta.Dimension
