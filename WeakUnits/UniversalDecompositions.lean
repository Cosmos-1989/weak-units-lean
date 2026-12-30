module
public import WeakUnits.ProjectedTriangles

@[expose] public section

/-! # The unique initial factorization and its stability under intermediate labels -/
namespace WeakUnits.Theta.Dimension.Decomposition
open Site Collapse
noncomputable section
variable {n : Nat} {X : SetPre (theta n)} {x} {a : X.obj x} {p q r : Decomposition X a}
theorem ident (p : Decomposition X a) : p.Triangle p ((theta n).unit _) :=
  ⟨(theta n).right _,X.ident _⟩

theorem trans {f : (theta n).hom p.shape q.shape} {g : (theta n).hom q.shape r.shape}
    (u : p.Triangle q f) (v : q.Triangle r g) :
    p.Triangle r ((theta n).mul f g) := by
  constructor
  · rw [← (theta n).assoc,u.1,v.1]
  rw [← X.comp,v.2,u.2]

def Initial (p : Decomposition X a) : Prop :=
  ∀ q : Decomposition X a, ∃ f, p.Triangle q f ∧ ∀ g, p.Triangle q g → g = f

theorem initial (k : Effective X) (h : Split p.map) : p.Initial := by
  intro q
  obtain ⟨f,e⟩ := k.same ((k.check _).mpr q.nd) h ((k.check _).mpr p.nd) q.map
    (q.comp.trans p.comp.symm)
  exact ⟨f,e,fun _ u => unique h u e⟩

theorem exists_split (a : X.obj x) : ∃ p : Decomposition X a, Split p.map := by
  obtain ⟨y,f,b,h,u,v⟩ := Collapse.decompose (S := Support.thetaSystem n) (X := X) a
  exact ⟨⟨y,f,b,u,v⟩,h⟩

theorem initial_iff (k : Effective X) (p : Decomposition X a) :
    p.Initial ↔ Split p.map := by
  refine ⟨fun h => ?_,initial k⟩
  obtain ⟨q,u⟩ := exists_split (X := X) a
  obtain ⟨f,v,-⟩ := h q
  obtain ⟨g,w,-⟩ := initial k u p
  obtain ⟨s,e⟩ := u
  obtain ⟨_,_,t⟩ := h p
  refine ⟨(theta n).mul f s,?_⟩
  rw [(theta n).assoc,← w.1,← (theta n).assoc s,e,(theta n).left]
  exact (t _ (trans v w)).trans (t _ (ident p)).symm

theorem rigid (hp : Split p.map) (hq : Split q.map) : p = q := by
  rcases p with ⟨y,f,b,u,w⟩
  rcases q with ⟨z,g,c,v,t⟩
  obtain ⟨rfl,h,j⟩ := (thetaClosed n).unique hp hq u v (w.trans t.symm)
  cases eq_of_heq h
  cases eq_of_heq j
  rfl

theorem through (k : Effective X) (h : Split p.map) (q : Decomposition X a)
    (t : Decomposition (yo q.shape) (x := x) q.map) (w : Split t.map) :
    p.shape = t.shape ∧ HEq p.map t.map ∧ HEq p.label (X.res t.label q.label) := by
  have e : X.res t.map (X.res t.label q.label) = a :=
    (X.comp _ _ _).trans ((congrArg (fun f => X.res f q.label) t.comp).trans q.comp)
  exact (thetaClosed n).unique h w p.nd (k _ q.nd _ t.nd) (p.comp.trans e.symm)

end
end WeakUnits.Theta.Dimension.Decomposition
