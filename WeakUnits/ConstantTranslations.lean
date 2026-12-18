module
public import WeakUnits.ParameterizedTetrahedron
public import WeakUnits.ParameterizedWhisker

@[expose] public section

/-! # Uniform identity and composition triangles obtained from vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

variable {f f' : Map K (Room X x a b)} {g g' : Map K (Room X x b c)} {r r' : Map K (Room X x a c)}

def fixed (x : C.Obj) (u : Vertex X a b) (K : Simp) : Map K (Room X x a b) where
  app _ := (Room X x a b).constant (((hom X a b).act (C.last x)).app u) _
  natural f _ := ((Room X x a b).constant_natural _ f).symm

theorem unit_left (f : Map K (Room X x a b)) : Form (fixed x (unit a) K) f f := by
  let v := f.thenMap ((repeatSource a b).val x)
  exact ⟨v.thenMap ((data _ _).val x),Pasting.Map.ext fun t => (v.app t).left,
    Pasting.Map.ext fun t => (v.app t).right,Pasting.Map.ext fun t => twice_out 0 (f.app t).val⟩

theorem unit_right (f : Map K (Room X x a b)) : Form f (fixed x (unit b) K) f := by
  let v := f.thenMap ((repeatTarget a b).val x)
  exact ⟨v.thenMap ((data _ _).val x),Pasting.Map.ext fun t => (v.app t).left,
    Pasting.Map.ext fun t => (v.app t).right,Pasting.Map.ext fun t => twice_out 1 (f.app t).val⟩

theorem constant_act {U V : Simp} (m : Map U V) (v : U.obj 0) (n) :
    m.app (U.constant v n) = V.constant (m.app v) n := m.natural _ v

theorem fixed_triangle {u : Vertex X a b} {v : Vertex X b c} {p : Vertex X a c}
    (h : Tri X u.val v.val p.val) (x : C.Obj) (K : Simp) :
    Form (fixed x u K) (fixed x v K) (fixed x p K) := by
  obtain ⟨w,l,r,z⟩ := h
  let t := (X.act (bothCols (C.last x))).app w
  let q : Map K (X.obj (rep x 2)) :=
    ⟨fun _ => (X.obj _).constant t _,fun f _ => ((X.obj _).constant_natural _ f).symm⟩
  refine ⟨q,Pasting.Map.ext ?_,Pasting.Map.ext ?_,Pasting.Map.ext ?_⟩
  · intro n _
    exact (constant_act (X.act (leg x .fst)) t n).trans
      (congrArg (fun y => (X.obj (susp x)).constant y n)
        ((Twin.col_act (X := X) (C.last x) 0 w).symm.trans
          (congrArg (X.act (up (C.last x))).app l)))
  · intro n _
    exact (constant_act (X.act (leg x .snd)) t n).trans
      (congrArg (fun y => (X.obj (susp x)).constant y n)
        ((Twin.col_act (X := X) (C.last x) 1 w).symm.trans
          (congrArg (X.act (up (C.last x))).app r)))
  intro n _
  exact (constant_act (X.act (leg x .out)) t n).trans
    (congrArg (fun y => (X.obj (susp x)).constant y n)
      ((Twin.out_act (X := X) (C.last x) w).symm.trans
        (congrArg (X.act (up (C.last x))).app z)))

theorem fixed_same {u v : Vertex X a b} (l : KanFibration (edgeBase A))
    (e : Same A u.val v.val) (x : C.Obj) (K : Simp) :
    Homotopic (fixed x u K) (fixed x v K) := by
  obtain ⟨w,rfl,rfl⟩ := edge_of_rel l e
  let z := ((hom X a b).act (C.last x)).app w
  refine .step ⟨fun _ i => (Room X x a b).act i z,fun t _ i => ((Room X x a b).comp t i z).symm,
    fun _ => ?_,fun _ => ?_⟩
  · exact (Pasting.Arc.pull_end z 0 _).symm.trans
      (congrArg (fun v => (Room X x a b).constant v _) (Pasting.Arc.natural _ _ _).symm)
  exact (Pasting.Arc.pull_end z 1 _).symm.trans
    (congrArg (fun v => (Room X x a b).constant v _) (Pasting.Arc.natural _ _ _).symm)

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
