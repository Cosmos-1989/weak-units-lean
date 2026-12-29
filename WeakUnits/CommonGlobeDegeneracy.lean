module
public import WeakUnits.GeneratorLift

@[expose] public section

/-! # Any two lowered labels of one globe admit a common nonidentity stabilizer -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

theorem disk_split {i j : Nat} (ji : j ≤ i) (hi : i ≤ n) :
    ∃ p : (theta n).hom (disk n i) (disk n j), Split p := by
  induction n generalizing i j with
  | zero => exact ⟨(),(),rfl⟩
  | succ n ih =>
    cases j with
    | zero =>
      obtain ⟨s⟩ := (thetaClosed (n+1)).connected (theta (n+1)).pt (disk (n+1) i)
      exact ⟨(theta (n+1)).last _,s,((theta (n+1)).unique _).trans
        ((theta (n+1)).unique _).symm⟩
    | succ j =>
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨p,s,h⟩ := ih (Nat.le_of_succ_le_succ ji) (Nat.le_of_succ_le_succ hi)
        exact ⟨up p,up s,(up_mul s p).trans ((congrArg up h).trans (up_unit _))⟩

theorem between (u : (Support.thetaSystem n).globe x)
    (v : (Support.thetaSystem n).globe y)
    (h : (Support.thetaSystem n).size y ≤ (Support.thetaSystem n).size x) :
    ∃ p : (theta n).hom x y, Split p := by
  obtain ⟨i,hi,rfl⟩ := (disk_class n _).mp u
  obtain ⟨j,hj,rfl⟩ := (disk_class n _).mp v
  rw [disk_size _ _ hj,disk_size _ _ hi] at h
  exact disk_split h hi

theorem higher {p : (theta n).hom g x} {q : (theta n).hom g y}
    (u : Split p) (v : Split q) (hg : (Support.thetaSystem n).globe g)
    (h : (Support.thetaSystem n).size y ≤ (Support.thetaSystem n).size x) :
    ∃ r, (theta n).mul p r = q := by
  obtain ⟨r,b⟩ := between (thetaSplitGlobe n u hg) (thetaSplitGlobe n v hg) h
  exact ⟨r,thetaGlobeActiveEq n hg (active_of_split _ (Collapse.compose u b))
    (active_of_split _ v)⟩

def Lowered (X : SetPre (theta n)) {g} (a : X.obj g) :=
  degree X a < (Support.thetaSystem n).size g

theorem lowered_iff (a : X.obj g) :
    Lowered X a ↔ ¬ Nondegenerate (Support.thetaSystem n) X a := by
  rw [← exact_iff]
  obtain ⟨x,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := X) a
  unfold Lowered
  rw [reduced u v e]
  exact ⟨Nat.ne_of_lt,Nat.lt_of_le_of_ne ((thetaClosed n).lower u)⟩

theorem fixed {p : (theta n).hom g x} (h : Split p)
    (k : (Support.thetaSystem n).size x < (Support.thetaSystem n).size g) :
    ∃ t, t ≠ (theta n).unit g ∧ (theta n).mul t p = p := by
  obtain ⟨s,e⟩ := h
  refine ⟨(theta n).mul p s,fun a => Nat.not_le_of_gt k
    ((thetaClosed n).lower (f := s) ⟨p,a⟩),?_⟩
  rw [(theta n).assoc,e,(theta n).right]

theorem stabilizes {p : (theta n).hom g x} {a : X.obj g}
    (e : Lowered X a) (b : X.obj x) (hp : Split p) (l : X.res p b = a)
    (v : Nondegenerate (Support.thetaSystem n) X b)
    {c : Y.obj g} (hg : (Support.thetaSystem n).globe g)
    (h : degree Y c ≤ degree X a) :
    ∃ t, t ≠ (theta n).unit g ∧ X.res t a = a ∧ Y.res t c = c := by
  obtain ⟨y,q,d,u,w,r⟩ := decompose (S := Support.thetaSystem n) (X := Y) c
  unfold Lowered at e
  rw [reduced hp v l] at e h
  rw [reduced u w r] at h
  obtain ⟨f,rfl⟩ := higher hp u hg h
  obtain ⟨t,ne,m⟩ := fixed hp e
  refine ⟨t,ne,?_,?_⟩
  · rw [← l,X.comp,m]
  rw [← r,Y.comp,← (theta n).assoc,m]

theorem common {a : X.obj g} {b : Y.obj g} (hg : (Support.thetaSystem n).globe g)
    (u : Lowered X a) (v : Lowered Y b) :
    ∃ t, t ≠ (theta n).unit g ∧ X.res t a = a ∧ Y.res t b = b := by
  rcases Nat.le_total (degree Y b) (degree X a) with e|e
  · obtain ⟨_,_,c,h,k,r⟩ := decompose (S := Support.thetaSystem n) (X := X) a
    exact stabilizes u c h r k hg e
  obtain ⟨_,_,c,h,k,r⟩ := decompose (S := Support.thetaSystem n) (X := Y) b
  obtain ⟨t,n,l,m⟩ := stabilizes v c h r k hg e
  exact ⟨t,n,m,l⟩

end Quotients
end
end WeakUnits.Theta.Dimension
