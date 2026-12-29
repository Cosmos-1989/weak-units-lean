module
public import WeakUnits.NerveOneSkeleton
public import WeakUnits.SingleHomotopy
public import WeakUnits.SimplexComponents

@[expose] public section

/-! # Single edges between vertices in a component, constant for equal vertices -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

variable {K : Space.{1} 0} {a b : K.pt () 0}

theorem still (u : K.pt () 0) : K.res () (Delta.drop 0) u = u := by
  rw [← Delta.to_zero (Delta.ident 0)]
  exact K.ident _

theorem connected (d : Fibrant K) (e : cls K a = cls K b) :
    ∃ z : K.pt () 1, K.res () (Delta.point 0) z = a ∧ K.res () (Delta.point 1) z = b := by
  obtain ⟨w,u,v⟩ := (Simplex.same (B := Simplex.disk 0) e).single d
  let x : (Simplex.disk 0).pt () 1 := ((),Delta.drop 1)
  refine ⟨w.app (p := ()) (k := 1) (Delta.ident 1,x),?_,?_⟩
  · exact (w.nat () (Delta.point 0) (p := ()) (q := ())
      (Delta.ident 1,x)).symm.trans ((app_eq (n := 0) u (p := ()) (k := 0)
        ((),Delta.drop 0)).trans (still (K := K) a))
  exact (w.nat () (Delta.point 1) (p := ()) (q := ())
    (Delta.ident 1,x)).symm.trans ((app_eq (n := 0) v (p := ()) (k := 0)
      ((),Delta.drop 0)).trans (still (K := K) b))

structure Path (a b : K.pt () 0) where
  value : K.pt () 1
  start : K.res () (Delta.point 0) value = a
  finish : K.res () (Delta.point 1) value = b
  constant : a = b → value = K.res () (Delta.drop 1) a

def path (d : Fibrant K) (e : cls K a = cls K b) : Path (K := K) a b := by
  by_cases h : a = b
  · subst b
    exact ⟨K.res () (Delta.drop 1) a,
      (K.comp (p := ()) (q := ()) () () (Delta.point 0) (Delta.drop 1) a).trans (still (K := K) a),
      (K.comp (p := ()) (q := ()) () () (Delta.point 1) (Delta.drop 1) a).trans (still (K := K) a),
      fun _ => rfl⟩
  exact ⟨_,(connected d e).choose_spec.1,(connected d e).choose_spec.2,fun r => (h r).elim⟩

end Edges
end
end WeakUnits.Rezk.Kan.MG
