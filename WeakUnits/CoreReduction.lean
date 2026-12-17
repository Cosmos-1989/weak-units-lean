module
public import WeakUnits.SiteIso
public import WeakUnits.ThetaSupportWreath

@[expose] public section

/-! # The lower-dimensional representables, Segal cores and boundaries on Θ -/
namespace WeakUnits.Theta.Reduction
open Site

theorem included_globe (n : Nat) (x : (theta n).Obj) :
    (Support.thetaSystem (n+1)).globe ((top n).i.obj x) ↔ (Support.thetaSystem n).globe x := by
  induction n with
  | zero => exact iff_of_true ⟨Nat.zero_le _,fun j => Fin.elim0 j⟩ trivial
  | succ n ih =>
    exact and_congr Iff.rfl (forall_congr' fun j => ih (Shape.slot x j))

theorem included_inert (n : Nat) {x y} {f : (theta n).hom x y}
    (h : (Support.thetaSystem n).inert f) :
    (Support.thetaSystem (n+1)).inert ((top n).i.map f) := by
  induction n with
  | zero => exact (Support.thetaSystem 1).inert_id _
  | succ n ih => exact ⟨h.1,fun i j u => ih (h.2 i j u)⟩

theorem higher_active (n : Nat) {x y} (f : (theta n).hom ((top n).r.obj x) y) :
    (Support.thetaSystem (n+1)).active ((top n).toHigher f) ↔
      (Support.thetaSystem n).active f := by
  induction n with
  | zero => exact iff_of_true ⟨⟨rfl,rfl⟩,fun _ j => Fin.elim0 j⟩ trivial
  | succ n ih =>
    constructor
    · exact fun h => ⟨h.1,fun i j k => (ih (Hom.inner f i j k)).mp (h.2 i j k)⟩
    exact fun h => ⟨h.1,fun i j k => (ih (Hom.inner f i j k)).mpr (h.2 i j k)⟩

theorem higher_image (n : Nat) {x y} (f : (theta n).hom ((top n).r.obj x) y) :
    (Support.thetaSystem (n+1)).image ((top n).toHigher f) =
      (top n).i.obj ((Support.thetaSystem n).image f) := by
  let H := top n
  let S := Support.thetaSystem n
  obtain ⟨g,k,t⟩ := S.spec f
  have e : (theta (n+1)).mul (H.toHigher (S.principal f)) (H.i.map (S.embed f)) =
      H.toHigher f := by
    rw [← H.higher ((theta (n+1)).mul _ _),H.target,H.lower,t]
  have r := ((Support.thetaSystem (n+1)).image_factor
    ((higher_active n _).mpr g) (included_inert n k)).1
  rw [e] at r
  exact r

theorem core (n : Nat) (x : (theta n).Obj) :
    ((top n).representable x).Takes (((Support.thetaSystem n).core x).pull (top n).r)
      ((Support.thetaSystem (n+1)).core ((top n).i.obj x)) := by
  intro y f
  change (theta n).hom ((top n).r.obj y) x at f
  change (Support.thetaSystem n).globe ((Support.thetaSystem n).image f) ↔
    (Support.thetaSystem (n+1)).globe ((Support.thetaSystem (n+1)).image ((top n).toHigher f))
  rw [higher_image,included_globe]

theorem boundary (n : Nat) (x : (theta n).Obj) :
    ((top n).representable x).Takes (((Support.thetaSystem n).proper x).pull (top n).r)
      ((Support.thetaSystem (n+1)).proper ((top n).i.obj x)) :=
  fun f => ((Support.thetaSystem n).proper_iff f).trans
    ((not_congr (higher_active n f).symm).trans ((Support.thetaSystem (n+1)).proper_iff _).symm)

theorem segal (n : Nat) {T : Pre (theta (n+1))} (h : (Support.thetaSystem (n+1)).Segal T) :
    (Support.thetaSystem n).Segal (T.pull (top n).i) := by
  intro x
  apply ((top n).exact_iff (T := T) (Site.top _)).mp
  exact ((top n).representable x).exact (core n x) ((top n).representable x).takes_full (h _)

end WeakUnits.Theta.Reduction
