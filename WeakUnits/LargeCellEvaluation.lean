module
public import WeakUnits.LargeCellFillers

@[expose] public section

/-! # Evaluation in a prescribed lifting square by recursion on small branching trees -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X Y Z T : Space.{1} n}
variable {G : Test n → Prop} {f : Hom X Y}
namespace Tree
variable {i : Problem G Y}
variable {S : Part X} {a : Input f i}
variable {U : Space.{u} n} {V : Space.{v} n} {g : Hom U V}

structure Square (G : Test n → Prop) (f : Hom X Y) (S : Part X) (g : Hom U V) where
  top : Hom S.obj U
  bottom : Hom (stage G f S) V
  agree : top.comp g = (unit G f S).comp bottom

namespace Square
variable (d : Square G f S g)

abbrev Answers (i : Problem G Y) (U : Space.{u} n) :=
  ∀ {p k}, i.face.obj.pt p k → Option (U.pt p k)

def Fits (a : Input f i) (v : Answers i U) (w : Hom i.space U) :=
  (∀ {p k} (x : i.face.obj.pt p k), v x = some (w.app x.val)) ∧
    ∀ e : Ready S a, w.comp g = (cell e).comp d.bottom

def fill (a : Input f i) (v : Answers i U) (t : i.space.pt p k) : Option (U.pt p k) :=
  if h : ∃ w, d.Fits a v w then some (h.choose.app t) else none

def eval : ∀ {p k}, Tree G f p k → Option (U.pt p k)
  | _, _, .seed x => if h : S.has x then some (d.top.app ⟨x,h⟩) else none
  | _, _, .node _ a t _ => d.fill a (fun x => eval (a x)) t

def results (a : Input f i) : Answers i U := fun u => d.eval (a u)

theorem on_cell (e : ∃ w, d.Fits a (d.results a) w) (t : i.space.pt p k) :
    d.eval (plug a t) = some (e.choose.app t) := by
  by_cases h : i.face.has t
  · rw [inside a ⟨t,h⟩]
    exact e.choose_spec.1 ⟨t,h⟩
  rw [outside a t h]
  exact dite_eq_left e

def Value (t : Tree G f p k) (v : U.pt p k) :=
  d.eval t = some v ∧ (∀ h : Good S t, g.app v = d.bottom.app ⟨t,h⟩) ∧
    ∀ {q l} (b : Op q p) (s : Delta l k), d.eval (t.res b s) = some (U.res b s v)

def Solved (a : Input f i) :=
  ∀ {p k} (x : i.face.obj.pt p k), ∃ v, d.Value (a x) v

variable {d}
def output (h : d.Solved a) (x : i.face.obj.pt p k) := (h x).choose

theorem value (h : d.Solved a) (x : i.face.obj.pt p k) : d.Value (a x) (output h x) :=
  (h x).choose_spec

def assemble (h : d.Solved a) (e : Match a) : Hom i.face.obj U where
  app := output h
  nat b s x := Option.some.inj ((value h _).1.symm.trans
    ((congrArg d.eval (e.natural b s x).symm).trans ((value h x).2.2 b s)))

theorem filler (h : d.Solved a) (e : Ready S a) (l : Lift i.face g) :
    ∃ w, d.Fits a (d.results a) w := by
  obtain ⟨w,r,t⟩ := l (assemble h e.toMatch) ((cell e).comp d.bottom)
    (Hom.ext fun x => ((value h x).2.1 (e.sub x)).trans
      (congrArg d.bottom.app (Subtype.ext (inside a x).symm)))
  exact ⟨w,fun x => (value h x).1.trans (congrArg some (app_eq r x).symm),fun _ => t⟩

end Square

end Tree

end
end WeakUnits.Rezk.Kan
