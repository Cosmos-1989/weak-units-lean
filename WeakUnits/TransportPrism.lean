module
public import WeakUnits.TrivializeLinks

@[expose] public section

/-! # Local systems along the interval, viewed on each test simplex -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {Y : Space} {A : Part Y} {e : Bool}


def prism (n : Nat) : Thin where
  Obj := Fin (n+1) × Bool
  le x y := x.1 ≤ y.1 ∧ interval.le x.2 y.2
  refl _ := ⟨Fin.le_refl _,interval.refl _⟩
  trans a b := ⟨Fin.le_trans a.1 b.1,interval.trans a.2 b.2⟩

def last (n : Nat) : (prism n).Obj := (Fin.last n,true)
theorem upper (x : (prism n).Obj) : (prism n).le x (last n) :=
  ⟨Fin.le_last _,fun _ => rfl⟩

def dom (s : Simplex (prism n) l) : Op l n :=
  ⟨fun i => (s.app i).1,fun h => (s.mono h).1⟩
def cod (s : Simplex (prism n) l) : Simplex interval l :=
  ⟨fun i => (s.app i).2,fun h => (s.mono h).2⟩

def graph (t : Simplex interval n) : Simplex (prism n) n :=
  ⟨fun i => (i,t.app i),fun h => ⟨h,t.mono h⟩⟩
def stalk (i : Fin (n+1)) : Simplex (prism n) 1 :=
  ⟨fun k => (i,Pasting.traverse.app k),fun h => ⟨Fin.le_refl _,Pasting.traverse.mono h⟩⟩
def pos (d : Bool) : Fin 2 := if d then 1 else 0
theorem eval_stalk (i : Fin (n+1)) (d : Bool) : (stalk i).app (pos d) = (i,d) := by
  cases d <;> rfl

structure Motion (Y : Space) (A : Part Y) (e : Bool) (D : Type) where
  init : ∀ {k}, Y.obj k → Links D k
  run : ∀ {k} (y : Y.obj k), A.holds y → Simplex interval k → Links D k
  base : ∀ {l k} (a : Op l k) y, (init y).pull a = init (Y.pull a y)
  nat : ∀ {l k} (a : Op l k) y p t, (run y p t).pull a =
    run (Y.pull a y) (A.stable a y p) (thenMap a t)
  start : ∀ {k} y p, run (k := k) y p (endpoint k e) = init y

namespace Motion
variable (M : Motion Y A e D) {y : Y.obj n}

theorem run_eq {y z : Y.obj n} {p : A.holds y} {q : A.holds z} (h : y = z) (t) :
    M.run y p t = M.run z q t := by cases h; rfl

def block (p : A.holds y) : Family (prism n) D where
  val s := M.run (Y.pull (dom s) y) (A.stable _ _ p) (cod s)
  nat u s := by
    rw [M.nat]
    have w : Y.pull u (Y.pull (dom s) y) = Y.pull (dom (thenMap u s)) y := Y.comp _ _ _
    exact M.run_eq w (cod (thenMap u s))

theorem block_graph (p : A.holds y) (t : Simplex interval n) :
    (M.block p).val (graph t) = M.run y p t :=
  M.run_eq (Y.unit y) t
end Motion
end Covering
end WeakUnits.Join
