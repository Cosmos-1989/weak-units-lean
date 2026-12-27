module
public import WeakUnits.FreeGlobularTest

@[expose] public section

/-! # Pasting for any model of the free extension -/
namespace WeakUnits.Theta
open Site
noncomputable section
namespace GlobularTest
variable {C : Cat} {S : Support C} {w z : C.Obj} {L H K : SetPre C} {I : Type}
    {l : NatMap L H} {t : I → H.obj w} {a : I → Bool → L.obj z}
    {l' : NatMap L K} {t' : I → K.obj w}
/-- A comparison can be computed in any isomorphic model with
the same lower skeleton and generators. -/
theorem Pastes.transport (h : Pastes S w l t)
    (e : SetIso H K) (v : l.seq e.to = l') (g : ∀ i, e.to.app (t i) = t' i) :
    Pastes S w l' t' := by
  subst l'
  have r {x} (s : H.obj x) : e.inv.app (e.to.app s) = s := e.left s
  have d {x} (i : I) (f : C.hom x w) :
      e.inv.app (K.res f (t' i)) = H.res f (t i) := by
    rw [← g i,e.inv.natural,e.left]
  have lower {x} (b : L.obj x) : e.inv.app ((l.seq e.to).app b) = l.app b := e.left _
  refine ⟨fun x _ _ u => h.lower x ((r _).symm.trans ((congrArg e.inv.app u).trans (r _))),
    ?_,?_,?_⟩
  · intro x i f
    rw [← h.boundary i f]
    constructor
    · rintro ⟨b,u⟩
      exact ⟨b,(lower b).symm.trans ((congrArg e.inv.app u).trans (d i f))⟩
    rintro ⟨b,u⟩
    exact ⟨b,(congrArg e.to.app u).trans ((e.to.natural f _).trans (congrArg (K.res f) (g i)))⟩
  · intro x i j f k q p u
    exact h.separate i j f k q p
      ((d i f).symm.trans ((congrArg e.inv.app u).trans (d j k)))
  obtain ⟨A,b,c⟩ := h.segal
  let B : Part K := ⟨fun s => A.has (e.inv.app s),by
    intro x y f s w
    rw [e.inv.natural]
    exact A.stable f w⟩
  refine ⟨B,?_,fun T k => e.symm.exact (fun _ => Iff.rfl) e.symm.takes_full (c T k)⟩
  intro x v
  change A.has (e.inv.app v) ↔ _
  rw [b]
  constructor
  · rintro (⟨y,u⟩|⟨i,f,u⟩)
    · exact .inl ⟨y,(congrArg e.to.app u).trans (e.right v)⟩
    exact .inr ⟨i,f,(congrArg (K.res f) (g i).symm).trans
      ((e.to.natural _ _).symm.trans ((congrArg e.to.app u).trans (e.right v)))⟩
  rintro (⟨y,rfl⟩|⟨i,f,rfl⟩)
  · exact .inl ⟨y,(lower y).symm⟩
  exact .inr ⟨i,f,(d i f).symm⟩

/-- The free extension exists and every solution of the universal
property satisfies the conclusion of the pasting theorem. -/
def Attaches (d : GlobeFaces S z w) (a : I → Bool → L.obj z) :=
  (∃ (H : SetPre C) (l : NatMap L H) (t : I → H.obj w), Free d l t a) ∧
    ∀ {H : SetPre C} (l : NatMap L H) (t : I → H.obj w), Free d l t a → Pastes S w l t

theorem attaches {n : Nat} {L H : SetPre (theta n)} {z w : (theta n).Obj}
    (s : NerveStep L H I w) (d : GlobeFaces (Support.thetaSystem n) z w)
    (k : StrictSegal (Support.thetaSystem n) H) : Attaches d (s.side d) := by
  have u := s.freeExtension d k
  refine ⟨⟨H,_,_,free_iff.mpr u⟩,?_⟩
  intro K l t v
  obtain ⟨e,b,c⟩ := u.comparison (free_iff.mp v)
  exact (pastes s).transport e b c

end GlobularTest
end
end WeakUnits.Theta
