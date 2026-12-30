module
public import WeakUnits.PuncturedResolution

@[expose] public section

/-! # The simplicial replacement attached to the ordinary proper colimit -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}

theorem path_eq {s t : (D.bundle x).obj n} (e : s = t) (h : ¬ A.has s.1)
    (k : ¬ A.has t.1) : thenMap (s.2 h) (Join.incl _ _) = thenMap (t.2 k) (Join.incl _ _) := by
  subst t
  rfl

include H in
theorem separated (p q : Frame D x n) (e : D.framePoint p = D.framePoint q)
    (h : ¬ A.has p.label) : p = q := by
  have eq : p.label = q.label := congrArg Sigma.fst e
  have path : p.path = q.path := D.path_eq e h (eq ▸ h : ¬ A.has q.label)
  rcases p with ⟨r,f⟩
  rcases q with ⟨s,g⟩
  change r = s at path
  subst s
  exact Frame.ext rfl (heq_of_eq (D.unique H _ f g h eq))

theorem attachment : SmallObject.Attachment (D.includeBar H) (D.attachBar H)
    (D.resolve H) D.base where
  comm := D.overlap H
  mono _ _ _ _ e := Subtype.ext (congrArg Sigma.fst e)
  cover t := by
    by_cases h : A.has t.1
    · exact Or.inl ((D.old_iff t).mpr h)
    exact Or.inr (D.covered t h)
  boundary p s e := by
    have h : A.has p.label := (D.old_iff (D.framePoint p)).mp ⟨s,e.symm⟩
    exact ⟨⟨p,h⟩,rfl⟩
  separate p q e h := D.separated H p q e fun a => h ((D.old_iff (D.framePoint p)).mpr a)

theorem pushout : SmallObject.Pushout (D.includeBar H) (D.attachBar H)
    (D.resolve H) D.base := (D.attachment H).pushout

end
end WeakUnits.Theta.Presentation
