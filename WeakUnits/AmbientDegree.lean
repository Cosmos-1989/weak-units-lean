module
public import WeakUnits.RaisedFibres
public import WeakUnits.ActiveEmbedding

@[expose] public section

/-! # The least dimension is unchanged by raising or by an active embedding -/

namespace WeakUnits.Theta
open Site Collapse CutMaps Dimension
noncomputable section
namespace Ambient
variable {n : Nat} (T : SetPre (theta (n+1)))

theorem size_inc {x} (h : (Support.thetaSystem n).globe x) :
    (Support.thetaSystem (n+1)).size ((inc n).obj x) = (Support.thetaSystem n).size x := by
  obtain ⟨j,hj,rfl⟩ := (disk_class n _).mp h
  rw [show (inc n).obj (disk n j) = disk (n+1) j from disk_inc hj,
    disk_size _ _ hj,disk_size _ _ (Nat.le.step hj)]

theorem raise_degree (r : (lower T).obj (topGlobe n).obj) :
    degree T (raise T r) = degree (lower T) r := by
  obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := lower T) r
  have w : Nondegenerate (Support.thetaSystem (n+1)) T (x := (inc n).obj y) b :=
    (pull_nd (Reduction.inclusion n) (X := T) (a := y) _).mp v
  have a : Split ((inc n).map p) := by
    obtain ⟨f,k⟩ := u
    exact ⟨(inc n).map f,by rw [← (inc n).comp,k,(inc n).ident]⟩
  have l := Collapse.compose (split _ (topGlobe n).globe) a
  have t : T.res ((theta (n+1)).mul ((topGlobe (n+1)).arrow ((inc n).obj (topGlobe n).obj))
      ((inc n).map p)) b = raise T r :=
    (T.comp _ _ _).symm.trans (congrArg (raise T) e)
  exact (reduced l w t).trans ((size_inc (thetaSplitGlobe n u (topGlobe n).globe)).trans
    (reduced u v e).symm)

theorem raised_iff (z : T.obj (topGlobe (n+1)).obj) :
    (∃ r, raise T r = z) ↔ ¬ Nondegenerate (Support.thetaSystem (n+1)) T z := by
  constructor
  · rintro ⟨r,rfl⟩
    exact degenerate T r
  intro h
  obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem (n+1)) (X := T) z
  have d : ¬ Tall (n+1) y := by
    intro t
    have l := top_of_tall _ _ t (thetaSplitGlobe _ u (topGlobe _).globe)
    have g : (Support.thetaSystem (n+1)).size y =
        (Support.thetaSystem (n+1)).size (topGlobe (n+1)).obj := congrArg _ l
    exact h ((exact_iff z).mp ((reduced u v e).trans g))
  have a := (Reduction.low_iff n y).mp (Classical.byContradiction
    fun k => d ((tall_iff _ _).mpr k))
  obtain ⟨x,rfl⟩ := a
  exact ⟨_,(total_raise T (x := x) b).symm.trans
    ((total_active (X := T) b (active_of_split _ u)).symm.trans
      ((congrArg (fun w => total (X := T) w) e).trans (total_self _)))⟩

theorem embedded_degree {A B : SetPre (theta n)} {m : NatMap A B}
    (h : ActiveEmbedding m) {x} (a : A.obj x) : degree B (m.app a) = degree A a := by
  obtain ⟨y,p,b,u,v,e⟩ := decompose (S := Support.thetaSystem n) (X := A) a
  exact (reduced u ((h.nd b).mp v) ((m.natural _ _).symm.trans
    (congrArg m.app e))).trans (reduced u v e).symm

end Ambient
end
end WeakUnits.Theta
