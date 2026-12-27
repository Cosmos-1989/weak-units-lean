module
public import WeakUnits.ThetaSpecification
public import WeakUnits.ChangeLabelling

@[expose] public section

/-! # Least dimension of a cell and the nondegenerate globe test -/

namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension
variable {n : Nat} {X Y : SetPre (theta n)} {x y z : (theta n).Obj}

/-- For the globes the size function of the active-inert system counts
the suspensions. -/
theorem disk_size (n j : Nat) (h : j ≤ n) :
    (Support.thetaSystem n).size (disk n j) = j := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change 1 + (0 + (Support.thetaSystem n).size (disk n j)) = j+1
      rw [ih j (by omega)]
      omega

/-- The size of the unique reduced shape. On globular sections this
is their least dimension, independently of the ambient dimension. -/
def degree (X : SetPre (theta n)) {x} (a : X.obj x) : Nat :=
  (Support.thetaSystem n).size
    (decompose (S := Support.thetaSystem n) (X := X) a).choose

theorem reduced {a : X.obj x} {p : (theta n).hom x y} {b : X.obj y}
    (u : Split p) (v : Nondegenerate (Support.thetaSystem n) X b) (e : X.res p b = a) :
    degree X a = (Support.thetaSystem n).size y := by
  let d := decompose (S := Support.thetaSystem n) (X := X) a
  obtain ⟨q,c,h,k,f⟩ := d.choose_spec
  exact congrArg (Support.thetaSystem n).size
    ((thetaClosed n).unique h u k v (f.trans e.symm)).1

theorem exact_iff (a : X.obj x) :
    degree X a = (Support.thetaSystem n).size x ↔
      Nondegenerate (Support.thetaSystem n) X a := by
  constructor
  · intro l
    obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := X) a
    obtain ⟨rfl,k⟩ := (thetaClosed n).rigid u ((reduced u v e).symm.trans l)
    have f := eq_of_heq k
    rw [f,X.ident] at e
    rw [← e]
    exact @v
  exact fun h => reduced (p := (theta n).unit x) ⟨_,(theta n).left _⟩ h (X.ident a)

theorem through_globe (a : X.obj x) (g : (Support.thetaSystem n).globe x) :
    degree X a ≤ n ∧ ∃ (p : (theta n).hom x (disk n (degree X a)))
        (b : X.obj (disk n (degree X a))),
      Split p ∧ Nondegenerate (Support.thetaSystem n) X b ∧ X.res p b = a := by
  obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := X) a
  obtain ⟨j,hj,rfl⟩ := (disk_class n _).mp (thetaSplitGlobe n u g)
  rw [reduced u v e,disk_size _ _ hj]
  exact ⟨hj,p,b,u,v,e⟩

theorem min_size (a : X.obj x) (f : (theta n).hom x y) (g : (Support.thetaSystem n).globe y)
    (b : X.obj y) (e : X.res f b = a) : degree X a ≤ (Support.thetaSystem n).size y := by
  obtain ⟨w,p,i,u,v,rfl⟩ := (Support.thetaSystem n).factor f
  obtain ⟨t,q,c,h,k,d⟩ := decompose (S := Support.thetaSystem n) (X := X) (X.res i b)
  have r := Collapse.compose (thetaGlobeSplit n _ ((Support.thetaSystem n).subglobe v g) u) h
  have l : X.res ((theta n).mul p q) c = a := by
    rw [← X.comp,d,X.comp,e]
  rw [reduced r k l]
  exact Nat.le_trans ((thetaClosed n).lower h) ((Support.thetaSystem n).le v)

theorem least (a : X.obj x) {j : Nat} (h : j ≤ n)
    (f : (theta n).hom x (disk n j)) (b : X.obj (disk n j)) (e : X.res f b = a) :
    degree X a ≤ j :=
  Nat.le_trans (min_size a f (disk_globe n j) b e) (Nat.le_of_eq (disk_size n j h))

end Dimension
end
end WeakUnits.Theta
