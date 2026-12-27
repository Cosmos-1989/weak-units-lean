module
public import WeakUnits.Resolution

@[expose] public section

/-! # Lifting joint boundaries through a cellular cover -/

namespace WeakUnits.Cells.FaceMap
universe u
variable {B C : Type u} {d directions : Nat}
    {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {X : Layer T}

/-- Lift a composable pair of boundaries, without specifying lifts
of its two inputs in advance. -/
def LiftsJoints (f : FaceMap S T) :=
  ∀ {i a b c}, T.P i a b c → ∃ x y z, S.P i x y z ∧ f.map x = a ∧ f.map y = b

theorem lifts_ident (S : Signature B d directions) : LiftsJoints (ident S) :=
  fun {_ a b c} t => ⟨a,b,c,t,rfl,rfl⟩

namespace Cover
variable (p : f.Cover X)

theorem onto_next (h : Function.Surjective f.map) : Function.Surjective p.next.map := by
  rintro ⟨a,x,y⟩
  obtain ⟨b,rfl⟩ := h a
  obtain ⟨s,rfl⟩ := p.onto b x
  obtain ⟨t,rfl⟩ := p.onto b y
  exact ⟨⟨b,s,t⟩,rfl⟩

/-- For a lower product lift the two pairs separately. For the new
top product choose just one lift of the common middle cell. -/
theorem joints (h : Function.Surjective f.map) (l : LiftsJoints f) :
    LiftsJoints p.next := by
  intro i a b c t
  cases t with
  | low j x y z w =>
    obtain ⟨a,b,c,k,rfl,rfl⟩ := l j
    obtain ⟨x',rfl⟩ := p.onto a x
    obtain ⟨y',rfl⟩ := p.onto a y
    obtain ⟨z',rfl⟩ := p.onto b z
    obtain ⟨w',rfl⟩ := p.onto b w
    exact ⟨_,_,_,.low k x' y' z' w',rfl,rfl⟩
  | @top hi a x y z =>
    obtain ⟨b,rfl⟩ := h a
    obtain ⟨x',rfl⟩ := p.onto b x
    obtain ⟨y',rfl⟩ := p.onto b y
    obtain ⟨z',rfl⟩ := p.onto b z
    exact ⟨_,_,_,.top hi x' y' z',rfl,rfl⟩

end Cover

end WeakUnits.Cells.FaceMap
