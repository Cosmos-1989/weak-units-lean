module
public import WeakUnits.FibreBoundaries

@[expose] public section

/-! # Transport of high-dimensional lifting across simplicial isomorphisms -/

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
variable {p : Map X Y}

variable {r : Nat} {q : Map Y Z}

theorem Higher.seq (h : Higher r p) (k : Higher r q) : Higher r (p.thenMap q) := by
  intro n d a b e
  obtain ⟨s,w,l⟩ := k n d (a.post p) b e
  obtain ⟨v,t,u⟩ := h n d a s w.symm
  exact ⟨v,t,(congrArg (fun j => j.post q) u).trans l⟩

theorem higher_trivial (r) (k : TrivialFibration p) : Higher r p := fun _ _ => k _

theorem higher_iso (f : SimpIso X K) (g : SimpIso Y L) {a : Map K L}
    (e : ∀ {n} (t : X.obj n), a.app (f.to.app t) = g.to.app (p.app t)) :
    Higher r p ↔ Higher r a := by
  have u : a = (f.inv.thenMap p).thenMap g.to := Map.ext fun x =>
    (congrArg a.app (f.right x)).symm.trans (e _)
  have v : p = (f.to.thenMap a).thenMap g.inv := Map.ext fun x =>
    (g.left _).symm.trans (congrArg g.inv.app (e x).symm)
  constructor
  · intro h
    rw [u]
    exact ((higher_trivial _ f.symm.trivial).seq h).seq (higher_trivial _ g.trivial)
  intro h
  rw [v]
  exact ((higher_trivial _ f.trivial).seq h).seq (higher_trivial _ g.symm.trivial)

end Skeleta
end WeakUnits.Pasting
