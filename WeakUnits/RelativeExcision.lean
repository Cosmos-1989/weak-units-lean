module
public import WeakUnits.ProblemChange
public import WeakUnits.SiteAttachment

@[expose] public section

/-! # Changing names on an attachment while keeping the old boundary fixed -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

variable {Q : SetPre C} {E : Part Q}
namespace PairMap
variable (f : PairMap B E)

/-- The preimage of the old part is old. Only the complements are
    required to correspond bijectively. -/
structure Excision (f : PairMap B E) : Prop where
  old : ∀ {x} (s : P.obj x), E.has (f.map.app s) → B.has s
  onto : ∀ {x} (t : Q.obj x), ¬ E.has t → ∃ s, f.map.app s = t
  one : ∀ {x} (s t : P.obj x), ¬ B.has s → ¬ B.has t → f.map.app s = f.map.app t → s = t

namespace Excision
variable {f} (h : Excision f)

def attachment (h : Excision f) :
    Site.Attachment E (full Q) (fun _ : Unit => P) (fun _ => B) where
  atCell _ := f.map
  old := top _
  land _ _ := trivial
  boundary _ s := ⟨h.old s,f.carry s⟩
  cover t _ k := ⟨(),h.onto t k⟩
  separate := by
    rintro _ ⟨⟩ ⟨⟩ s t a b e
    cases h.one s t a b e
    rfl

include h

theorem ext {u v : (space (full Q) T).obj n}
    (l : (select T (top E)).app u = (select T (top E)).app v)
    (r : (f.all.back T).app u = (f.all.back T).app v) : u = v := by
  apply Label.ext
  intro x t _
  by_cases k : E.has t
  · exact Label.at_eq l _ k
  obtain ⟨s,rfl⟩ := h.onto t k
  exact Label.at_eq r s trivial

theorem descend (a : (space E T).obj n) (s : (space (full P) T).obj n)
    (e : (select T (top B)).app s = (f.back T).app a) :
    ∃ u : (space (full Q) T).obj n, (select T (top E)).app u = a ∧
      (f.all.back T).app u = s := by
  obtain ⟨u,d,_⟩ := h.attachment.pushout a (fun _ => s) (fun _ t k => Label.at_eq e.symm t k)
  exact ⟨u,d.1,Label.ext fun t _ => d.2 () t⟩

end Excision

end PairMap

end WeakUnits.Theta.Attachment
