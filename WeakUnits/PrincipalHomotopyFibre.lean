module
public import WeakUnits.RecoverResolved
public import WeakUnits.ConeHomotopyFibre

@[expose] public section

/-! # The extension space over a principal attachment is the homotopy fibre of constants -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
variable {S : Stage B} {d : Problem B T U}
variable (S : Stage B) (d : Problem B T U)
open Pasting.Fillers (obstruction finish)
open Diagram.Base (constants)

noncomputable def resolvedIso : SimpIso (S.Coherent d) (S.resolved d) :=
  ⟨S.packResolved d,S.unpackResolved d,unpack_pack,pack_unpack⟩

theorem compare_equiv (h : InjectiveFibrant T) : HEquiv (S.compare d) := by
  refine HEquiv.cancel_right (HEquiv.of_iso (S.resolvedIso d)) ?_
  change HEquiv ((S.compare d).thenMap (S.packResolved d))
  rw [pack_compare]
  exact S.replace_equiv d h

variable {R : Support C} (s : (S.family d).limit.obj 0)

abbrev homotopyFibre := (S.based d).coneFibre s

/-- The equivalence is over the space of principal values. No truncation
or connectedness condition on the presentation category is needed. -/
theorem homotopy_fibre (a : S.Proper R) (h : SegalFibrant R T) :
    ∃ e : Map d.solutions (S.homotopyFibre d s), HEquiv e ∧
      e.thenMap (Pasting.Fork.last _ _) = d.localize S.globe.label := by
  obtain ⟨e,k,w⟩ := (S.based d).cone_equivalence s (local_acyclic a h d)
    (S.projection_kan d h.injective)
  exact ⟨(S.compare d).thenMap e,(S.compare_equiv d h.injective).comp k,
    congrArg (fun f => (S.compare d).thenMap f) w⟩

end Stage
end WeakUnits.Theta.Attachment
