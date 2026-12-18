module
public import WeakUnits.TransportPrism

@[expose] public section

/-! # Extending the transports over vertices outside the given subspace -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {Y : Space} {A : Part Y} {e : Bool}

namespace Motion
variable (M : Motion Y A e D) {y : Y.obj n}

theorem eval (v : Y.obj 0) (p : A.holds v) (a : D) :
    (M.run (Y.pull (Pasting.repeatAt 0) v) (A.stable _ _ p) Pasting.traverse).atPair
      (pos e) (pos e) a a ↔ (M.init v).atPair 0 0 a a := by
  let j : Op 0 1 := vertex (pos e)
  have w : Y.pull j (Y.pull (Pasting.repeatAt 0) v) = v :=
    (Y.comp j _ v).trans ((congrArg (fun s => Y.pull s v)
      (show thenMap j (Pasting.repeatAt 0) = ident 0 from
        map_eq fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans (Y.unit _))
  have h : thenMap j Pasting.traverse = endpoint 0 e := by
    apply map_eq
    intro _
    change Pasting.traverse.app (pos e) = e
    cases e <;> rfl
  have l := M.nat j _ (A.stable (Pasting.repeatAt 0) _ p) Pasting.traverse
  rw [h,M.run_eq (p := A.stable j _ (A.stable (Pasting.repeatAt 0) _ p)) (q := p) w,M.start] at l
  exact iff_of_eq (congrArg (fun r : Links D 0 => r.atPair 0 0 a a) l)

noncomputable def jump (v : Y.obj 0) (d : Bool) : Links.Leg (fun a => (M.init v).atPair 0 0 a a) := by
  classical
  by_cases p : A.holds v
  · let s := M.run (Y.pull (Pasting.repeatAt 0) v) (A.stable _ _ p) Pasting.traverse
    exact ⟨s.atPair (pos d) (pos e),fun h => (M.eval v p _).mp (s.dst h),
      fun h k => s.det h k,fun h k => s.det (s.rev h) (s.rev k),fun a h => by
        obtain ⟨b,r⟩ := s.move ((M.eval v p _).mpr h) (pos d)
        exact ⟨b,s.rev r⟩⟩
  exact Links.trivialLeg _

theorem restricted (v : Y.obj 0) (p : A.holds v) (d : Bool) :
    (M.jump v d).rel =
      (M.run (Y.pull (Pasting.repeatAt 0) v) (A.stable _ _ p) Pasting.traverse).atPair
      (pos d) (pos e) := by
  unfold jump
  rw [dite_eq_left p]

theorem stays (v : Y.obj 0) (a b : D) :
    (M.jump v e).rel a b → a = b := by
  intro h
  by_cases p : A.holds v
  · rw [M.restricted v p] at h
    exact (M.run _ _ _).diag h
  unfold jump at h
  rw [dite_eq_right p] at h
  exact h.1

noncomputable def legs (y : Y.obj n) (t : Simplex interval n) (i : Fin (n+1)) :
    Links.Leg (fun a => (M.init y).atPair i i a a) where
  rel := (M.jump (Y.pull (vertex i) y) (t.app i)).rel
  dst h := by
    have k := (M.jump _ _).dst h
    rw [← M.base] at k
    exact k
  inj := (M.jump _ _).inj
  det := (M.jump _ _).det
  onto a h := (M.jump _ _).onto a (by rw [← M.base]; exact h)
end Motion
end Covering
end WeakUnits.Join
