module
public import WeakUnits.VertexTransport

@[expose] public section

/-! # The unique homotopy with the prescribed initial simplex and vertex motions -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {Y : Space} {A : Part Y} {e : Bool}

namespace Motion
variable (M : Motion Y A e D) {y : Y.obj n}

noncomputable def extend (y : Y.obj n) (t : Simplex interval n) :=
  (M.init y).change (M.legs y t)

theorem natural (u : Op l n) (y : Y.obj n) (t : Simplex interval n) :
    (M.extend y t).pull u = M.extend (Y.pull u y) (thenMap u t) := by
  apply Links.ext
  intro i j a b
  change (∃ x z, (M.jump (Y.pull (vertex (u.app i)) y) _).rel a x ∧
    (M.init y).atPair (u.app i) (u.app j) x z ∧
    (M.jump (Y.pull (vertex (u.app j)) y) _).rel b z) ↔
    (∃ x z, (M.jump (Y.pull (vertex i) (Y.pull u y)) _).rel a x ∧
    (M.init (Y.pull u y)).atPair i j x z ∧
    (M.jump (Y.pull (vertex j) (Y.pull u y)) _).rel b z)
  rw [Y.comp,Y.comp,← M.base u y]
  rfl

theorem starts (y : Y.obj n) : M.extend y (endpoint n e) = M.init y := by
  apply Links.ext
  intro i j a b
  constructor
  · rintro ⟨x,z,h,g,k⟩
    cases M.stays _ _ _ h
    cases M.stays _ _ _ k
    exact g
  intro h
  obtain ⟨x,u⟩ := (M.legs y (endpoint n e) i).onto a ((M.init y).src h)
  obtain ⟨z,v⟩ := (M.legs y (endpoint n e) j).onto b ((M.init y).dst h)
  cases M.stays _ _ _ u
  cases M.stays _ _ _ v
  exact ⟨_,_,u,h,v⟩

theorem vert (p : A.holds y) (t : Simplex interval n) (i : Fin (n+1)) (a b : D) :
    (M.legs y t i).rel a b ↔ (M.block p).meet _ (upper (n := n))
      ((graph t).app i) ((graph (endpoint n e)).app i) a b := by
  have h := (M.block p).at_map _ upper (stalk i) (pos (t.app i)) (pos e) a b
  erw [eval_stalk i e,eval_stalk i (t.app i)] at h
  refine Iff.trans ?_ h.symm
  change (M.jump (Y.pull (vertex i) y) _).rel a b ↔ _
  erw [M.restricted _ (A.stable (vertex i) _ p) (t.app i)]
  have k : Y.pull (Pasting.repeatAt 0) (Y.pull (vertex i) y) = Y.pull (dom (stalk i)) y :=
    Y.comp _ _ _
  erw [M.run_eq (p := A.stable (Pasting.repeatAt 0) _ (A.stable (vertex i) _ p))
    (q := A.stable (dom (stalk i)) _ p) k]
  rfl
end Motion
end Covering
end WeakUnits.Join
