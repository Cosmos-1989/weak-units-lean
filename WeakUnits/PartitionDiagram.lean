module
public import WeakUnits.BlockOrdinals
public import WeakUnits.FamilyMaps

@[expose] public section

/-! # The strict diagram of products of ordered partitions over the base presentations -/

namespace WeakUnits.Cutting
open CutMaps Join
noncomputable section
namespace Partitions
variable {E : Type} {B : Thin} (S : Slots E B) (R : E → E → Prop) (h : Listed E)
  {b c d : B.Obj}

def fibre (b : B.Obj) : Thin where
  Obj := ∀ j, Ranked R (S.occ b j)
  le p q := ∀ j, Ranked.Refines (p j) (q j)
  refl _ _ _ _ := id
  trans u v j x y e := v j x y (u j x y e)

def read (b : B.Obj) : OrderIso (fibre S R b) (S.fibre R b) where
  to p j := (p j).cuts
  reflect _ _ := forall_congr' fun _ => Ranked.cuts_iff
  inj := fun {_ _} e => funext fun j => Ranked.cuts_injective (congrFun e j)
  onto f := ⟨fun j => Ranked.ofCuts h (f j),funext fun j => Ranked.cuts_of h (f j)⟩

def push (e : B.le b c) : Map (fibre S R b) (fibre S R c) where
  app p j := (p (S.parent e j)).restrict h (S.incl e j)
  mono {_ _} u j := Ranked.restrict_mono _ _ _ (u (S.parent e j))

theorem push_cuts (e : B.le b c) (p) :
    (read S R h c).to ((push S R h e).app p) =
      ((S.diagram R).up e).app ((read S R h b).to p) :=
  funext fun j => Ranked.restrict_cuts _ h (S.incl e j)

theorem push_id (b) (p) : (push S R h (B.refl b)).app p = p := by
  apply (read S R h b).inj
  erw [push_cuts,(S.diagram R).unit]

theorem push_comp (e : B.le b c) (g : B.le c d) (p) :
    (push S R h g).app ((push S R h e).app p) = (push S R h (B.trans e g)).app p := by
  apply (read S R h d).inj
  erw [push_cuts,push_cuts,push_cuts,(S.diagram R).mul]

def total : Thin where
  Obj := Σ b, (fibre S R b).Obj
  le p q := ∃ e : B.le p.1 q.1, (fibre S R q.1).le ((push S R h e).app p.2) q.2
  refl p := by
    refine ⟨B.refl _,?_⟩
    erw [push_id]
    exact (fibre S R _).refl _
  trans := by
    rintro p q t ⟨e,u⟩ ⟨g,v⟩
    have k := (push S R h g).mono u
    erw [push_comp] at k
    exact ⟨_,(fibre S R _).trans k v⟩

def totalIso : OrderIso (total S R h) (Family.bundle S R) where
  to p := ⟨p.1,(read S R h p.1).to p.2⟩
  reflect p q := by
    apply exists_congr
    intro e
    exact ((read S R h q.1).reflect _ _).trans
      (iff_of_eq (congrArg (fun f => (S.fibre R q.1).le f ((read S R h q.1).to q.2))
        (push_cuts S R h e p.2)))
  inj := by
    rintro ⟨b,p⟩ ⟨c,q⟩ e
    obtain rfl : b = c := congrArg Sigma.fst e
    exact congrArg (Sigma.mk b) ((read S R h b).inj (eq_of_heq (Sigma.mk.inj e).2))
  onto := by
    rintro ⟨b,p⟩
    obtain ⟨q,rfl⟩ := (read S R h b).onto p
    exact ⟨⟨_,q⟩,rfl⟩

end Partitions
end
end WeakUnits.Cutting
