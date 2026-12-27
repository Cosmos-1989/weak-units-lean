module
public import WeakUnits.SquareNerve
public import WeakUnits.NamingIsomorphism
public import WeakUnits.LabelledPadding

@[expose] public section

/-! # The period-one class in the example is killed by an actual unary substitution -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

open Panel Short Pasting Pasting.Integral

open Theta.Positive PureSite Native.FreeSource Native.Diagram Wiring.Address
open PureSite.Term (presentations change)

open Ribbon

abbrev tagged := name width p

def splitting : SimpIso actual (Bar.nerve (presentations tagged)) := by
  let h := naming width (p := p) seamless
  have i := isoOfInverse (change (erase Box).nerve tagged) h.inverse h.left h.right
  let j : SimpIso (Bar.nerve (presentations ((erase Box).word (name width p))))
      (Bar.nerve (presentations tagged)) := i.symm
  exact Eq.mp (congrArg (fun a : Alphabet.Word (two Box) =>
    SimpIso (Bar.nerve (presentations a)) (Bar.nerve (presentations tagged))) (forget_name width p)) j

def named : Primitive (Bar.nerve (presentations tagged)) := detected.carry splitting

abbrev endsOf := Construction.Ends p

def pad (s : endsOf) := Construction.substitution p (Construction.size p) s
abbrev enlarge (s : endsOf) := Bar.induced (change (pad s).nerve tagged)

theorem length : Construction.size p = 11 := congrArg (· + 2) nine

theorem killed (s : endsOf) (u : H₁ (Bar.nerve (presentations tagged))) :
    push (enlarge s) u = 0 := by
  obtain ⟨_,e⟩ := Construction.contracts p s seamless (Nat.le_of_eq two_branches.symm)
  exact contract_zero e u

theorem example_square :
    detected.cocycle.pair (cls detected.cycle) = 1 ∧
    cls detected.cycle ≠ 0 ∧
    push splitting.to (cls detected.cycle) ≠ 0 ∧
    ∃ s : endsOf, push (splitting.to.thenMap (enlarge s)) (cls detected.cycle) = 0 := by
  obtain ⟨s⟩ := Construction.choose p seamless (Nat.le_of_eq two_branches.symm)
  exact ⟨detected.period,nontrivial,named.nonzero,s,(push_seq _ _ _).trans (killed s _)⟩

end
end WeakUnits.Cells.Plane.SquareExample
