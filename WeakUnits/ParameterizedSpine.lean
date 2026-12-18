module
public import WeakUnits.ArrowAssociator
public import WeakUnits.TimeVertices
public import WeakUnits.FibreLifting

@[expose] public section

/-! # Segal sections of an arbitrary simplicial family of composable arrows -/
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

def family (X : Pre (wreath C)) (K : Simp) : SetPre (wreath C) where
  obj R := Map K (X.obj R)
  res f t := t.thenMap (X.act f)
  ident t := Pasting.Map.ext fun u => X.ident (t.app u)
  comp f g t := Pasting.Map.ext fun u => X.comp f g (t.app u)

def takeStrip (p : Strip (family X K) R) (t : K.obj m) : Strip (X.level m) R where
  obj i hi := (p.obj i hi).app t
  col j := (p.col j).app t
  left j := congrArg (fun f => Pasting.Map.app f t) (p.left j)
  right j := congrArg (fun f => Pasting.Map.app f t) (p.right j)

def spans (p : Strip (family X K) R) : Map K ((ground X).spans R).space where
  app t := asSpine (ground X) (takeStrip p t)
  natural u t := Pasting.Over.Fields.Record.ext
    (Pasting.Over.Fields.Record.ext rfl fun i => (p.obj i.val _).natural u t)
    (fun j => (p.col j).natural u t)

theorem assemble (g : (ground X).Good S.wreathSystem) (p : Strip (family X K) R) :
    ∃ u : (family X K).obj R, ∀ j, ((family X K).res (column R j) u) = p.col j := by
  obtain ⟨u,e⟩ := Pasting.TrivialFibration.lift_map (g.spinal R) (spans p)
  exact ⟨u,fun j => Pasting.Map.ext fun t =>
    congrArg (fun z : Map K ((ground X).spans R).space => (z.app t).item j) e⟩

theorem segment (t : (family X K).obj (rep x n)) (i j l) (u : i ≤ j) (v : j ≤ l) (w : l ≤ n) :
    Triangle (family X K) x (part _ x n t i j u (Nat.le_trans v w)) (part _ x n t j l v w)
      (part _ x n t i l (Nat.le_trans u v) w) := by
  let D := family X K
  let r := triangle i j l u v w
  let p := D.res (test r (allId x n)) t
  exact ⟨p,(part_adj (K := D) p (0 : Fin 2)).symm.trans
    (part_res (K := D) t (allId x n) r (i := 0) (j := 1) (by decide) (by decide)),
    (part_adj (K := D) p (1 : Fin 2)).symm.trans
    (part_res (K := D) t (allId x n) r (i := 1) (j := 2) (by decide) (by decide)),
    part_res (K := D) t (allId x n) r (i := 0) (j := 2) (by decide) (by decide)⟩

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
