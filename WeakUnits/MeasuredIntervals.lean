module
public import WeakUnits.MeasuredDiagrams

@[expose] public section

/-! # Equality of arities on an interval forces all its columns to be active -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

namespace String
variable {R : Profile (n+1)} {l m u : Nat} {N : System A.next (site n)}
    {r : Arity (headLayer N)} (s : String N a R.outer) (h : d < 4)

abbrev Requests (R : Profile (n+1)) := Pick (site n) R.outer (topGlobe n).obj

def full (R : Profile (n+1)) (l u : Nat) : Requests R l u :=
  fun j _ _ => ⟨(R.slot j).arrow,(R.slot j).pos⟩

def hitsAll (e : Requests R l u) :=
  ∀ j a b, (Support.thetaSystem n).active (e j a b).val

theorem compare_read (v : Measured N r) (t : l < u) (w : u ≤ R.outer.len) (e : Requests R l u) :
    r.count (s.read h l u t w e) ≤ r.count (s.read h l u t w (full R l u)) ∧
    (r.count (s.read h l u t w e) = r.count (s.read h l u t w (full R l u)) → hitsAll e) := by
  induction t with
  | refl =>
    rw [singleton,singleton]
    have a := v.bound (P := R.slot ⟨l,w⟩) _
      (e ⟨l,w⟩ (Nat.le_refl _) (Nat.lt_succ_self l)).property (s.cell ⟨l,w⟩)
    refine ⟨a.1,fun k j b c => ?_⟩
    obtain rfl : j = ⟨l,w⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ c) b)
    exact a.2 k
  | @step u t ih =>
    rw (config := { transparency := .default }) [snoc _ _ t,snoc _ _ t,r.sum,r.sum]
    have a := v.bound (P := R.slot ⟨u,w⟩) _
      (e ⟨u,w⟩ (Nat.le_of_lt t) (Nat.lt_succ_self u)).property (s.cell ⟨u,w⟩)
    have b := ih (Nat.le_of_lt w) (e.clip (Nat.le_refl _) (Nat.le_succ _))
    refine ⟨Nat.add_le_add b.1 a.1,fun k j c d => ?_⟩
    have aux {i j x y : Nat} (u : i ≤ x) (v : j ≤ y) (e : i+j = x+y) :
        i = x ∧ j = y := by omega
    have eq := aux b.1 a.1 k
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ d) with e|e
    · obtain rfl : j = ⟨u,w⟩ := Fin.ext e
      exact a.2 eq.2
    · exact b.2 eq.1 j c e

end String

end Native
end
end WeakUnits.Cells
