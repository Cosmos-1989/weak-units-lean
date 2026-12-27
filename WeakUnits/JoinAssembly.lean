module
public import WeakUnits.JoinSegments

@[expose] public section

/-! # Assembling the two faces gives the nerve of the categorical join -/
namespace WeakUnits.Join.Nerves
open CutMaps CutMaps.Nerve
variable {I J : Thin} {m n : Nat}

namespace Faces
variable (z : Faces (simp I) (simp J) n)

def put (i : (ordinal n).Obj) : (sum I J).Obj :=
  if h : (show Bool from z.cut.app i) = false then
    Sum.inl ((extract z.left).app ⟨i,h⟩)
  else Sum.inr ((extract z.right).app ⟨i,(Bool.not_eq_false _).mp h⟩)

theorem put_left (i) (h : z.cut.app i = false) :
    z.put i = Sum.inl ((extract z.left).app ⟨i,h⟩) := dite_eq_left h

theorem put_right (i) (h : z.cut.app i = true) :
    z.put i = Sum.inr ((extract z.right).app ⟨i,h⟩) :=
  dite_eq_right (by rw [h]; decide)

def assemble : Simplex (sum I J) n where
  app := z.put
  mono := by
    intro i j h
    cases u : (show Bool from z.cut.app i) with
    | false =>
      rw [z.put_left i u]
      cases v : (show Bool from z.cut.app j) with
      | false =>
        rw [z.put_left j v]
        exact (extract z.left).mono (x := ⟨i,u⟩) (y := ⟨j,v⟩) h
      | true => rw [z.put_right j v]; exact True.intro
    | true =>
      have v := z.cut.mono h u
      rw [z.put_right i u,z.put_right j v]
      exact (extract z.right).mono (x := ⟨i,u⟩) (y := ⟨j,v⟩) h

theorem cut_eq : thenMap z.assemble (side I J) = z.cut := by
  apply map_eq
  intro i
  change (side I J).app (z.put i) = _
  cases h : (show Bool from z.cut.app i) with
  | false => rw [z.put_left i h]; exact h.symm
  | true => rw [z.put_right i h]; exact h.symm

theorem one {z w : Faces (simp I) (simp J) n} (e : z.assemble = w.assemble) : z = w := by
  have eq := z.cut_eq.symm.trans ((congrArg (thenMap · (side I J)) e).trans w.cut_eq)
  rcases z with ⟨u,a,b⟩
  rcases w with ⟨v,c,d⟩
  change u = v at eq
  subst v
  have l : extract a = extract c := by
    apply map_eq
    intro i
    have t := congrArg (fun s : Simplex (sum I J) n => s.app i.val) e
    unfold assemble at t
    dsimp only at t
    rw [put_left _ _ i.property,put_left _ _ i.property] at t
    exact Sum.inl.inj t
  have r : extract b = extract d := by
    apply map_eq
    intro i
    have t := congrArg (fun s : Simplex (sum I J) n => s.app i.val) e
    unfold assemble at t
    dsimp only at t
    rw [put_right _ _ i.property,put_right _ _ i.property] at t
    exact Sum.inr.inj t
  rw [← recover a,← recover b,l,r,recover c,recover d]

end Faces

def combine : Pasting.Map (join (simp I) (simp J)) (simp (sum I J)) :=
  ⟨fun z => z.assemble,fun _ _ => rfl⟩

theorem whole (s : Simplex (sum I J) n) : combine.app (split.app s) = s := by
  apply map_eq
  intro i
  let z := split.app s
  change Faces.put z i = _
  cases h : (show Bool from z.cut.app i) with
  | false => rw [Faces.put_left _ _ h]; exact left_eq (s.app i) h
  | true => rw [Faces.put_right _ _ h]; exact right_eq (s.app i) h

def joinIso (I J : Thin) : Pasting.SimpIso (simp (sum I J)) (join (simp I) (simp J)) :=
  ⟨split,combine,whole,fun z => Faces.one (whole z.assemble)⟩

end WeakUnits.Join.Nerves
