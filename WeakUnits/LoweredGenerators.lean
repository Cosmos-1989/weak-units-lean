module
public import WeakUnits.CommonGlobeDegeneracy

@[expose] public section

/-! # Comparison by the generators sent to identities -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

/-- The only tests here are restrictions to the embedded generating globes. -/
def Respects (X Y : SetPre (theta n)) {x} (a : X.obj x) (b : Y.obj x) : Prop :=
  ∀ {g} (i : (theta n).hom g x), (Support.thetaSystem n).globe g →
    (Support.thetaSystem n).inert i →
    Lowered X (X.res i a) → Lowered Y (Y.res i b)

theorem trans {Z : SetPre (theta n)} {a : X.obj x} {b : Y.obj x} {c : Z.obj x}
    (h : Respects X Y a b) (k : Respects Y Z b c) : Respects X Z a c :=
  fun i g t l => k i g t (h i g t l)

theorem cancel {p : (theta n).hom x y} (hp : Split p) {a : X.obj y} {b : Y.obj y}
    (h : Respects X Y (X.res p a) (Y.res p b)) : Respects X Y a b := by
  intro g i hg hi u
  obtain ⟨j,hj,rfl⟩ := lift_globe p hp i hg hi
  rw [← X.comp] at u
  rw [← Y.comp]
  exact h j hg hj u

theorem imposed (p : (theta n).hom x y) (a : X.obj y) :
    Respects (yo y) X p (X.res p a) := by
  intro g i _ _ h
  rw [X.comp,lowered_iff]
  exact fun k => (lowered_iff _).mp h (factor_nd k rfl)

theorem reflected (p : (theta n).hom x y) {a : X.obj y} (h : OnArrows X a) :
    Respects X (yo y) (X.res p a) p := by
  intro g i hg _ t
  unfold Lowered at *
  rw [X.comp,h _ hg] at t
  exact t

def paired (y z : (theta n).Obj) : SetPre (theta n) where
  obj x := (theta n).hom x y × (theta n).hom x z
  res i a := ((theta n).mul i a.1,(theta n).mul i a.2)
  ident _ := Prod.ext ((theta n).left _) ((theta n).left _)
  comp i j _ := Prod.ext ((theta n).assoc i j _).symm ((theta n).assoc i j _).symm

/-- If the second leg respects all the relations of the first, any dimension drop
of the first would give a simultaneous nontrivial stabilizer. -/
theorem first_nd {p : (theta n).hom x y} {q : (theta n).hom x z}
    (u : Nondegenerate (Support.thetaSystem n) (paired y z) (p,q))
    (h : Respects (yo y) (yo z) p q) :
    Nondegenerate (Support.thetaSystem n) (yo y) p := by
  apply of_globes (thetaClosed n) (thetaCells n)
  intro g i hg hi
  apply Classical.byContradiction
  intro e
  have k := (lowered_iff _).mpr e
  obtain ⟨r,nr,l,m⟩ := common hg k (h i hg hi k)
  obtain ⟨t,nt,f⟩ := (thetaCells n).extend i hi r nr
  exact nt ((thetaClosed n).stabilizer u (Prod.ext (f p l) (f q m)))

theorem recover {p : (theta n).hom x y} {q : (theta n).hom x z}
    (hp : Split p) (h : Respects (yo y) (yo z) p q) :
    ∃ f, (theta n).mul p f = q := by
  obtain ⟨w,r,⟨a,b⟩,hr,hd,e⟩ := decompose (S := Support.thetaSystem n)
    (X := paired y z) (p,q)
  have l : (theta n).mul r a = p := congrArg Prod.fst e
  have k : (theta n).mul r b = q := congrArg Prod.snd e
  subst p q
  have u : Nondegenerate (Support.thetaSystem n) (yo y) a :=
    first_nd hd (cancel (X := yo y) (Y := yo z) hr (a := a) (b := b) h)
  obtain ⟨s,hs⟩ := hp
  have s' : Split a := ⟨(theta n).mul s r,((theta n).assoc _ _ _).trans hs⟩
  have v := u a s' ((theta n).unit y) ((theta n).right _)
  obtain ⟨rfl,t⟩ := (thetaClosed n).rigid s' (Nat.le_antisymm ((thetaClosed n).lower s') v)
  rw [eq_of_heq t,(theta n).right]
  exact ⟨b,rfl⟩

end Quotients
end
end WeakUnits.Theta.Dimension
