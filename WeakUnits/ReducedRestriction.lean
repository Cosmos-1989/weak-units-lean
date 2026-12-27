module
public import WeakUnits.DimensionPreserving
public import WeakUnits.TruncationIso

@[expose] public section

/-! # Detecting reduced labels under fully faithful restrictions -/

namespace WeakUnits.Theta
open Site Collapse
noncomputable section
namespace Dimension
variable {n : Nat} {X Y : SetPre (theta n)} {x y z : (theta n).Obj}

variable {m : Nat} {F : Fun (theta m) (theta n)} {a b : (theta m).Obj}

theorem of_stabilizers {v : X.obj x}
    (h : ∀ f : (theta n).hom x x, X.res f v = v → f = (theta n).unit x) :
    Nondegenerate (Support.thetaSystem n) X v := by
  intro y p u w e
  obtain ⟨s,k⟩ := u
  have g : (theta n).mul p s = (theta n).unit x := by
    apply h
    rw [← e,X.comp,(theta n).assoc,k,(theta n).right]
  exact (thetaClosed n).lower (f := s) ⟨p,g⟩

theorem pull_nd (e : FullyFaithful F) (v : X.obj (F.obj a)) :
    Nondegenerate (Support.thetaSystem m) (X.pull F) (x := a) v ↔
      Nondegenerate (Support.thetaSystem n) X v := by
  constructor
  · intro h
    apply of_stabilizers
    intro f k
    obtain ⟨u,rfl⟩ := e.full f
    have g := (thetaClosed m).stabilizer h (f := u) k
    rw [g,F.ident]
  intro h
  apply of_stabilizers
  intro f k
  apply e.faithful
  rw [F.ident]
  exact (thetaClosed n).stabilizer h (f := F.map f) k

theorem image_nd (e : FullyFaithful F) (v : (theta m).hom a b) :
    Nondegenerate (Support.thetaSystem m) (yo b) v ↔
      Nondegenerate (Support.thetaSystem n) (yo (F.obj b)) (F.map v) := by
  constructor
  · intro h
    apply of_stabilizers
    intro f k
    obtain ⟨u,rfl⟩ := e.full f
    change (theta n).mul (F.map u) (F.map v) = F.map v at k
    rw [← F.comp] at k
    rw [(thetaClosed m).stabilizer h (f := u) (e.faithful k),F.ident]
  intro h
  apply of_stabilizers
  intro f k
  apply e.faithful
  rw [F.ident]
  exact (thetaClosed n).stabilizer h (f := F.map f)
    ((F.comp f v).symm.trans (congrArg F.map k))

theorem Effective.restrict (h : Effective X) (e : FullyFaithful F) : Effective (X.pull F) := by
  intro y v u z f w
  apply (pull_nd e _).mpr
  exact h _ ((pull_nd e _).mp u) (F.map f) ((image_nd e _).mp w)

theorem lower_shape {q : (theta (n+1)).Obj} (v : (X.pull (Reduction.top n).r).obj q)
    (h : Nondegenerate (Support.thetaSystem (n+1)) (X.pull (Reduction.top n).r) v) :
    ∃ w, (Reduction.top n).i.obj w = q := by
  let R := Reduction.top n
  have u := Reduction.projection_split n q
  have w : (X.pull R.r).res (R.projection q) (X.res (R.counit (R.r.obj q)) v) = v :=
    (X.comp _ _ _).trans ((congrArg (fun f => X.res f v) (R.triangle_r _)).trans (X.ident v))
  exact ⟨_,((thetaClosed _).rigid u (Nat.le_antisymm ((thetaClosed _).lower u)
    (h _ u _ w))).1.symm⟩

theorem lower_domain {q : (theta (n+1)).Obj}
    (f : (theta (n+1)).hom q ((Reduction.top n).i.obj x))
    (h : Nondegenerate (Support.thetaSystem (n+1)) (yo ((Reduction.top n).i.obj x)) f) :
    ∃ w, (Reduction.top n).i.obj w = q := by
  let R := Reduction.top n
  obtain ⟨a,k,_⟩ := R.factor f
  have u := Reduction.projection_split n q
  exact ⟨_,((thetaClosed _).rigid u (Nat.le_antisymm ((thetaClosed _).lower u)
    (h _ u (R.i.map a) k))).1.symm⟩

theorem Effective.raise (h : Effective X) : Effective (X.pull (Reduction.top n).r) := by
  have k : Effective ((X.pull (Reduction.top n).r).pull (Reduction.top n).i) :=
    h.pull (Reduction.restricted (Reduction.inclusion n) X).symm
  intro q v u
  obtain ⟨b,rfl⟩ := lower_shape v u
  intro r f w
  obtain ⟨a,rfl⟩ := lower_domain f w
  obtain ⟨g,rfl⟩ := (Reduction.inclusion n).full f
  exact (pull_nd (Reduction.inclusion n) _).mp (k _
    ((pull_nd (Reduction.inclusion n) _).mpr u) g ((image_nd (Reduction.inclusion n) _).mpr w))

end Dimension
end
end WeakUnits.Theta
