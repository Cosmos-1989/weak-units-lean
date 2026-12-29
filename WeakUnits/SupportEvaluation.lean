module
public import WeakUnits.SupportExpressions

@[expose] public section

/-! # Evaluation on a square with specified pointwise homotopy inverses -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded
open Pasting.Restriction
variable {A B : Pre C} {b : Bool}
structure Data (J : I → Test C) (A B X Y : Pre C) where
  top : Transform A X
  bottom : Transform B Y
  arrow : Transform X Y
  witness : ∀ x, Inverse ((SmallObject.map J arrow).val x)

namespace Data
variable (d : Data J A B X Y)

def side : (b : Bool) → Transform (pairObj A B b) (pairObj X Y b)
  | false => d.top
  | true => d.bottom

def inverse (r : Raw J Y x n) : Option (Raw J X x n) :=
  if h : r.Good then some (((d.witness x).back.app ⟨r,h⟩).val) else none

def travel (s : List Bool) (u : Arrow n 1) :
    {b : Bool} → Raw J (pairObj X Y b) x n → Option (Raw J (pairObj X Y b) x n)
  | false,r => if h : r.Good then some (((d.witness x).left.run s ⟨r,h⟩ u).val) else none
  | true,r => if h : r.Good then some (((d.witness x).right.run s ⟨r,h⟩ u).val) else none

def eval : {b : Bool} → {x : C.Obj} → {n : Nat} → Expr J A B b x n →
    Option (Raw J (pairObj X Y b) x n)
  | b,x,_,.seed t => some (.old (((d.side b).val x).app t))
  | _,_,_,.vertical u t => (eval t).map (Raw.vert u)
  | _,_,_,.horizontal f t => (eval t).map (Raw.horiz f)
  | _,_,_,.forward t => (eval t).map (Raw.map d.arrow)
  | _,_,_,.node i a t h => assemble i (fun u => eval (a u)) t h
  | _,_,_,.branch i v t => (eval t).bind (child i v)
  | _,_,_,.back t => (eval t).bind d.inverse
  | _,_,_,.sweep s u t => (eval t).bind (d.travel s u)

def Reach (b : Bool) (r : Raw J (pairObj X Y b) x n) : Prop :=
  ∃ t, d.eval t = some r

def Contains (b : Bool) (r : ((pairObj X Y b).obj x).obj n) : Prop :=
  d.Reach b (x := x) (n := n) (.old r)

theorem seed (b : Bool) (r : ((pairObj A B b).obj x).obj n) :
    d.Contains b (((d.side b).val x).app r) := ⟨.seed r,rfl⟩

theorem vertical (u : Arrow m n) {t : ((pairObj X Y b).obj x).obj n} (k : d.Contains b t) :
    d.Contains b (((pairObj X Y b).obj x).act u t) := by
  obtain ⟨r,h⟩ := k
  exact ⟨.vertical u r,by rw [eval,h];rfl⟩

theorem horizontal (f : C.hom x y) {t : ((pairObj X Y b).obj y).obj n} (k : d.Contains b t) :
    d.Contains b (((pairObj X Y b).act f).app t) := by
  obtain ⟨r,h⟩ := k
  exact ⟨.horizontal f r,by rw [eval,h];rfl⟩

theorem forward {t : (X.obj x).obj n} (k : d.Contains false t) :
    d.Contains true ((d.arrow.val x).app t) := by
  obtain ⟨r,h⟩ := k
  exact ⟨.forward r,by rw [eval,h];rfl⟩

end Data

end Bounded
end
end WeakUnits.Theta
