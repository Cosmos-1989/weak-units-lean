module
public import WeakUnits.TruncationIso
public import WeakUnits.FixedSegal
public import WeakUnits.CoreReduction
public import WeakUnits.PastingTheorem

@[expose] public section

/-! # Strict lower nerves and their labellings on the larger site -/
namespace WeakUnits.Theta
open Site
variable {C D : Cat} {X Y K L : SetPre C} {A B : Part X} {F G : Part Y}

theorem Site.UniqueOn.transfer (h : UniqueOn K A B) (e : SetIso K L) : UniqueOn L A B := by
  refine ⟨h.inc,?_,?_⟩
  · intro p
    obtain ⟨q,k⟩ := h.onto (p.post e.inv)
    exact ⟨q.post e.to,(congrArg (fun v => Label.post v e.to) k).trans
      (Label.ext fun _ _ => e.right _)⟩
  intro p q eq
  have g := h.one (p.post e.inv) (q.post e.inv) (congrArg (fun v => Label.post v e.inv) eq)
  exact Label.ext fun s u => (e.right _).symm.trans
    ((congrArg e.to.app (Label.at_eq g s u)).trans (e.right _))

theorem Site.SetIso.uniqueOn (e : SetIso X Y) (a : e.Takes A F) (b : e.Takes B G)
    (h : UniqueOn K F G) : UniqueOn K A B := by
  refine ⟨fun s k => (b s).mpr (h.inc _ ((a s).mp k)),?_,?_⟩
  · intro p
    obtain ⟨q,k⟩ := h.onto (e.symm.back a.reverse p)
    exact ⟨e.back b q,(congrArg (e.back a) k).trans (e.retr a p)⟩
  intro p q eq
  have g := h.one (e.symm.back b.reverse p) (e.symm.back b.reverse q)
    (congrArg (e.symm.back a.reverse) eq)
  exact (e.retr b p).symm.trans ((congrArg (e.back b) g).trans (e.retr b q))

namespace Reduction
variable (H : Reduction D C) {M : SetPre D}

theorem unique_raise (h : UniqueOn (M.pull H.i) A B) :
    UniqueOn M (A.pull H.r) (B.pull H.r) := by
  refine ⟨Below.pull h.inc H.r,?_,?_⟩
  · intro p
    obtain ⟨q,k⟩ := h.onto (H.lowerLabel p)
    exact ⟨H.upperLabel q,(congrArg H.upperLabel k).trans (H.upper_lower p)⟩
  intro p q e
  have k := h.one (H.lowerLabel p) (H.lowerLabel q) (congrArg H.lowerLabel e)
  exact (H.upper_lower p).symm.trans ((congrArg H.upperLabel k).trans (H.upper_lower q))

theorem unique_lower (k : Below A B) (h : UniqueOn M (A.pull H.r) (B.pull H.r)) :
    UniqueOn (M.pull H.i) A B := by
  refine ⟨k,?_,?_⟩
  · intro p
    obtain ⟨q,l⟩ := h.onto (H.upperLabel p)
    exact ⟨H.lowerLabel q,(congrArg H.lowerLabel l).trans (H.lower_upper p)⟩
  intro p q e
  have l := h.one (H.upperLabel p) (H.upperLabel q) (congrArg H.upperLabel e)
  exact (H.lower_upper p).symm.trans ((congrArg H.lowerLabel l).trans (H.lower_upper q))

variable {n : Nat}

theorem strictBelow {N : SetPre (theta (n+1))} :
    (height (n+1)).StrictBelow N ↔
      StrictSegal (Support.thetaSystem n) (N.pull (top n).i) := by
  constructor
  · intro h x
    apply (top n).unique_lower (Site.top _)
    exact ((top n).representable x).uniqueOn (core n x) ((top n).representable x).takes_full
      (h _ ((thetaBasis n).included _))
  intro h y l
  obtain ⟨x,rfl⟩ := (low_iff n y).mp l
  exact ((top n).representable x).symm.uniqueOn (SetIso.Takes.reverse (core n x))
    (SetIso.Takes.reverse ((top n).representable x).takes_full) ((top n).unique_raise (h x))

theorem strict_nerve {N : SetPre (theta n)} (h : StrictSegal (Support.thetaSystem n) N) :
    (height (n+1)).StrictBelow (N.pull (top n).r) :=
  strictBelow.mpr fun x => (h x).transfer (restricted (inclusion n) N)

end Reduction

variable {n : Nat} {N : SetPre (theta n)} {T : Pre (theta (n+1))}

noncomputable def assigned (a : Transform N.const (T.pull (Reduction.top n).i)) :=
  (height (n+1)).fixed ((Reduction.top n).extend a)

theorem assigned_segal (a : Transform N.const (T.pull (Reduction.top n).i))
    (s : StrictSegal (Support.thetaSystem n) N)
    (k : SegalFibrant (Support.thetaSystem (n+1)) T) :
    (Support.thetaSystem (n+1)).Segal (assigned a) :=
  (thetaBasis n).fixed_discrete (K := N.pull (Reduction.top n).r)
    ((Reduction.top n).extend a) (Reduction.strict_nerve s)
    (cylinders_of_retracts (Moving.of_injective k.injective)) k.locality

end WeakUnits.Theta
