module
public import WeakUnits.AssignedFibrancy

@[expose] public section

/-! # The Segal lifting problem for the right extension is the restricted skeleton problem -/

namespace WeakUnits.Theta.Basis
open Site SmallObject
open Pasting (HEquiv WeakMap TrivialFibration)
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {A B X Y Z : Pre C} {x : C.Obj} {n : Nat}

variable {z : C.Obj} {P : Pasting.Simp} {U V : Pasting.Sub P}
variable (b : Basis d H)

theorem right_exact (b : Basis d H) (A : Part (yo (C := C) z)) :
    Exact (d.right X) A (full _) ↔ Exact X (A.inter (d.sk z)) (d.sk z) := by
  constructor
  · intro h
    refine ⟨Part.snd _ _,?_⟩
    intro P U V i p q e
    have u : (d.inflate p).post (Site.test (d.right X) i) = (d.whole q).restr (top A) :=
      congrArg d.inflate e
    obtain ⟨t,l,r⟩ := h.choose_spec i (d.inflate p) (d.whole q) u
    exact ⟨b.lowerAll t,b.inflate_inj
      ((congrArg (fun z => Label.restr z (top A)) (b.whole_lowerAll t)).trans l),
      b.whole_inj ((congrArg (fun z => Label.post z (Site.test (d.right X) i))
        (b.whole_lowerAll t)).trans r)⟩
  intro h
  refine ⟨top _,?_⟩
  intro P U V i p q e
  have u : (b.extract p).post (Site.test X i) =
      (b.lowerAll q).restr (Part.snd A (d.sk z)) := by
    apply b.inflate_inj
    exact (congrArg (fun v => Label.post v (Site.test (d.right X) i)) (b.inflate_extract p)).trans
      (e.trans (congrArg (fun v => Label.restr v (top A)) (b.whole_lowerAll q).symm))
  obtain ⟨t,l,r⟩ := h.choose_spec i (b.extract p) (b.lowerAll q) u
  exact ⟨d.whole t,(congrArg d.inflate l).trans (b.inflate_extract p),
    (congrArg d.whole r).trans (b.whole_lowerAll q)⟩

theorem right_segal (b : Basis d H) (k : SegalFibrant S X) : SegalFibrant S (d.right X) :=
  ⟨b.right_injective (H.restrict_injective k.injective),
    fun z => (exact_mapping _).mp ((b.right_exact _).mpr
      (d.sk_exact (cylinders_of_retracts (Moving.of_injective k.injective)) k.locality z))⟩

end
end WeakUnits.Theta.Basis
