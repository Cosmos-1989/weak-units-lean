module
public import WeakUnits.WordSaturation

@[expose] public section

/-! # Representing every localized arrow into a target with weak extension -/
namespace WeakUnits.Ordinary.Relative
universe u v
variable {C : Relative.{u,v}} {x y z : C.Obj}
/-- Extension along an inverted arrow, with the equality required
only in the localization. -/
def LocalTarget (C : Relative.{u,v}) (z : C.Obj) : Prop :=
  ∀ {x y : C.Obj} (a : C.Hom x y), C.weak a → ∀ b : C.Hom x z,
    ∃ c : C.Hom y z, C.embed.map (C.mul a c) = C.embed.map b

theorem LocalTarget.word (t : LocalTarget C z) (p : C.Word x y) (b : C.Hom y z) :
    ∃ f : C.Hom x z, C.embed.map f =
      C.loc.mul (Quotient.mk (C.equations _ _) p) (C.embed.map b) := by
  induction p with
  | arrow a => exact ⟨C.mul a b,C.embed.mul a b⟩
  | undo a w =>
    obtain ⟨c,e⟩ := t a w b
    refine ⟨c,?_⟩
    change C.embed.map c = C.loc.mul (C.invert a w).inv (C.embed.map b)
    rw [← e,C.embed.mul]
    refine Eq.trans ?_ (C.loc.assoc (C.invert a w).inv (C.invert a w).to (C.embed.map c))
    exact ((congrArg (fun k => C.loc.mul k (C.embed.map c)) (C.invert a w).counit).trans
      (C.loc.left _)).symm
  | join p q hp hq =>
    obtain ⟨c,e⟩ := hq b
    obtain ⟨f,k⟩ := hp c
    refine ⟨f,?_⟩
    rw [k,e]
    exact (C.loc.assoc (Quotient.mk _ p) (Quotient.mk _ q) (C.embed.map b)).symm

theorem LocalTarget.represents (t : LocalTarget C z) (a : C.loc.Hom x z) :
    ∃ f : C.Hom x z, C.embed.map f = a := by
  refine Quotient.inductionOn a ?_
  intro p
  obtain ⟨f,e⟩ := t.word p (C.one z)
  exact ⟨f,e.trans (C.loc.right _)⟩

theorem LocalTarget.equivalent (s : Saturated C) (t : LocalTarget C z) :
    Nonempty (Iso C.loc x z) ↔ ∃ f : C.Hom x z, C.weak f := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨f,e⟩ := t.represents i.to
    refine ⟨f,s f ?_⟩
    unfold BecomesUnit
    rw [e]
    exact ⟨i.inv,i.unit,i.counit⟩
  rintro ⟨f,h⟩
  exact ⟨C.invert f h⟩

end WeakUnits.Ordinary.Relative
