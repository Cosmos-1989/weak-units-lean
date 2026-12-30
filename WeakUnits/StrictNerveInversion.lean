module
public import WeakUnits.DecodingEquations

@[expose] public section

/-! # The positive nerve of a nonunital strict tower is fully faithful over a boundary map -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T}
    {U : Tower w S n} {V : Tower w T n}
open Tower
theorem full (k : Map f U.system V.system) :
    ∃ p : Strict f U V, p.onNerve = k := by
  induction U generalizing C with
  | last A =>
    cases V with
    | last L =>
      refine ⟨.last (k.atShape ()),?_⟩
      apply map_ext
      intro x a v
      cases x
      rfl
  | step h A U ih =>
    cases V with
    | step _ L V =>
      obtain ⟨p,e⟩ := ih (V := V) (inner (N := U.system) (M := V.system) (h := h) k)
      refine ⟨.step (outer k) p,?_⟩
      change String.extendMap (p := outer k) p.onNerve h = k
      rw [e]
      exact reconstruct k

theorem faithful {p q : Strict f U V} (e : p.onNerve = q.onNerve) : p = q := by
  induction p with
  | last a =>
    cases q with
    | last b =>
      have t : a = b := congrArg (fun r => r.atShape ()) e
      cases t
      rfl
  | @step B C d n S T f h A L U V a b ih =>
    cases q with
    | step c z =>
      change String.extendMap (p := a) b.onNerve h = String.extendMap (p := c) z.onNerve h at e
      obtain rfl := outer_eq h e
      have k : b.onNerve = z.onNerve := by
        apply map_ext
        intro x Q s
        apply bead_one (N := V.system)
        refine (String.bead_map b.onNerve s).symm.trans (Eq.trans ?_ (String.bead_map z.onNerve s))
        exact congrArg (fun t => push t (String.bead (N := U.system) s)) e
      cases ih k
      rfl

end
end WeakUnits.Cells.Native.Decoding
