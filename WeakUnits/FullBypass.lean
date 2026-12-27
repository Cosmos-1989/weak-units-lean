module
public import WeakUnits.BypassHistory

@[expose] public section

/-! # Intrinsic horizontal characterization of full diagrams -/
namespace WeakUnits.Rewriting
namespace Bypass
variable {P : Rules} {x y z : Word P} {l m : History P} {i j k : Nat}
theorem append (h : Unused l i j) (g : Unused m j k) : Unused (l ++ m) i k := by
  induction h with
  | nil => exact g
  | cons b _ ih => exact .cons b (ih g)

/-- First position just beyond a history on the left. -/
theorem after (h : Run x l y) (z : Word P) :
    Unused (frame [] z l) x.length y.length := by
  induction h with
  | nil => exact .nil _
  | @cons x y s l e _ ih =>
    subst x
    exact .cons (.inr ⟨s.right.length,by simp [Step.src,Step.pad,Nat.add_assoc],
      by simp [Step.dst,Step.pad,Nat.add_assoc]⟩) ih

theorem before (l : History P) (h : i < x.length) : Unused (frame x [] l) i i := by
  induction l with
  | nil => exact .nil _
  | cons s _ ih =>
    exact .cons (.inl ⟨by simp only [Step.pad,List.length_append]; omega,rfl⟩) ih

theorem bypass (p q : Path P) (h : z ≠ []) :
    Unused (p.tensor ((Path.id z).tensor q)).steps p.src.length p.dst.length := by
  apply append (after p.runs _)
  simp only [Path.tensor,Path.id,show frame (P := P) [] q.src [] = [] from rfl,
    List.nil_append,frame_frame,List.append_nil]
  apply before
  have k := List.length_pos_iff.mpr h
  rw [List.length_append]
  omega

def Supported (p : Cell P) : Prop :=
  p.count ≠ 0 ∧ ∀ (u v : Cell P) (z : Word P),
    p = u.tensor ((Cell.id z).tensor v) → z = []

theorem supported_iff (p : Path P) : Supported (Cell.ofPath p) ↔ Full p.src p.steps := by
  constructor
  · intro h
    exact Classical.byContradiction fun w => by
      rcases dichotomy p w with r|⟨i,j,u,a,v,t,_,_⟩
      · exact h.1 r
      exact List.cons_ne_nil a [] (h.2 u v [a] t)
  intro h
  refine ⟨fun r => h.1 (List.length_eq_zero_iff.mp r),?_⟩
  intro u v z e
  obtain ⟨s,rfl⟩ := u.rep
  obtain ⟨t,rfl⟩ := v.rep
  let d := s.tensor ((Path.id z).tensor t)
  have k : Path.agree p d := Cell.eq.mp e
  have f : Full d.src d.steps := k.1 ▸ ((full_exchange p.runs k.2).mp h)
  exact Classical.byContradiction fun a => f.2 s.src.length
    (by
      have g := List.length_pos_iff.mpr a
      change s.src.length < (s.src ++ (z ++ t.src)).length
      simp only [List.length_append]
      omega) _ (bypass s t a)

end Bypass
end WeakUnits.Rewriting
