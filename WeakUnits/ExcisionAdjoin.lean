module
public import WeakUnits.ExcisionEquivalence

@[expose] public section

/-! # Excision after adjoining a principal section with its restrictions -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
variable {Q : SetPre C} {E : Part Q}
namespace PairMap.Excision
variable {f : PairMap E B} (h : f.Excision)
variable {s : Q.obj x} {p : P.obj x} (e : f.map.app s = p)

def enlarge (e : f.map.app s = p) : PairMap (adjoin E s) (adjoin B p) where
  map := f.map
  carry := by
    intro y t a
    rcases a with m|⟨u,rfl⟩
    · exact .inl (f.carry _ m)
    exact .inr ⟨u,(congrArg (P.res u) e.symm).trans (f.map.natural u _).symm⟩

include h

theorem enlarged : (enlarge e).Excision where
  old := by
    intro y t a
    by_cases m : E.has t
    · exact .inl m
    obtain ⟨u,r⟩ := a.resolve_left (fun m' => m (h.old t m'))
    exact .inr ⟨u,h.reflects m u ((congrArg (P.res u) e).trans r)⟩
  onto t k := h.onto t (fun a => k (.inl a))
  one t u l r a := h.one t u (fun k => l (.inl k)) (fun k => r (.inl k)) a

omit h in
theorem lift_out (e : f.map.app s = p) (m : ¬ B.has p) : ¬ E.has s :=
  fun a => m ((congrArg B.has e).mp (f.carry _ a))

theorem lift_principal (e : f.map.app s = p) (m : ¬ B.has p) {t : Q.obj y}
    (u : C.hom x y) (w : P.res u (f.map.app t) = p) : Q.res u t = s :=
  h.reflects (lift_out e m) u (w.trans e.symm)

end PairMap.Excision

end WeakUnits.Theta.Attachment
