module
public import WeakUnits.IdentityTranslation

@[expose] public section

/-! # Identifying a natural span with the identity through a common span -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

variable {D : Pre C} {p q : Transform D P}

theorem Equiv.keep (P : Pre C) : Equiv (keep P) :=
  fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem Equiv.comp {f : Transform P Q} {g : Transform Q D} (h : Equiv f) (k : Equiv g) :
    Equiv (f.thenMap g) := fun x => (h x).comp (k x)

theorem Equiv.cancel_right {f : Transform P Q} {g : Transform Q D} (w : Equiv g)
    (k : Equiv (f.thenMap g)) : Equiv f := fun x => HEquiv.cancel_right (w x) (k x)

theorem Equiv.cancel_left {f : Transform P Q} {g : Transform Q D} (w : Equiv f)
    (k : Equiv (f.thenMap g)) : Equiv g := fun x => HEquiv.cancel_left (w x) (k x)

/-- Two maps from a common replacement are compared through a larger
span. Every map of apices here is an objectwise homotopy equivalence. -/
def IsIdentity (p q : Transform D P) : Prop :=
  Equiv p ∧ ∃ (R : Pre C) (l r : Transform R P) (i : Transform D R) (s : Transform P R),
    Equiv l ∧ i.thenMap l = p ∧ i.thenMap r = q ∧
      s.thenMap l = keep P ∧ s.thenMap r = keep P

theorem IsIdentity.isEquiv (h : IsIdentity p q) : Equiv q := by
  obtain ⟨e,R,l,r,i,s,k,u,v,w,z⟩ := h
  have a : Equiv i := Equiv.cancel_right k (u.symm ▸ e)
  have b : Equiv s := Equiv.cancel_right k (w.symm ▸ Equiv.keep _)
  have d : Equiv r := Equiv.cancel_left b (z.symm ▸ Equiv.keep _)
  exact v ▸ a.comp d

theorem IsIdentity.pointwise (h : IsIdentity p q) (x : C.Obj) :
    Homotopic (p.val x) (q.val x) := by
  obtain ⟨e,R,l,r,i,s,k,u,v,w,z⟩ := h
  have b : Equiv s := Equiv.cancel_right k (w.symm ▸ Equiv.keep _)
  obtain ⟨t,_,d⟩ := b x
  have m : Homotopic ((s.val x).thenMap (l.val x)) ((s.val x).thenMap (r.val x)) :=
    .of_eq (congrArg (fun j => Transform.val j x) (w.trans z.symm))
  rw [← u,← v]
  exact (((d.post (l.val x)).symm.trans ((m.pre t).trans
    (d.post (r.val x)))).pre (i.val x))

open Pasting.Track
open Pasting.Cylinder (const)

def first (P : Pre C) : Transform (P.tensor (simplex 1)) P :=
  ⟨fun _ => ⟨Prod.fst,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def time (P : Pre C) (i : Fin 2) : Transform P (P.tensor (simplex 1)) :=
  ⟨fun _ => ⟨fun x => (x,const i _),fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem projection (P : Pre C) : Equiv (first P) := fun x =>
  ⟨(time P 1).val x,.symm (.step
    ⟨fun t u => (t.1,maximum t.2 u),fun _ _ _ => rfl,
      fun t => Prod.ext rfl (max_zero t.2),fun t => Prod.ext rfl (max_one t.2)⟩),
    .refl _⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
