module
public import WeakUnits.GridRecognition
public import WeakUnits.PureSupport

@[expose] public section

/-! # The coproduct and product formula for the rectangular nerve, with all outer actions -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family

variable {F : Family S n}

def Grids.selection (G : Grids F) (a : B) : Selection (site n) (F.nerve a) where
  has t := G.has (a := a) t
  res f u t h := G.res f t u h

noncomputable def Grids.rect (G : Grids F) (a : B) : Space (Rect.axes n) :=
  (G.selection a).discrete.pull (Rect.rho n)

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    {t s : (Rect.product n).Obj} {m k : Nat}

/-- A rectangular array of composable hom arrays, with the entire string
of objects recorded. The parameter is present also when the string is empty. -/
structure Row (a : B) (m : Nat) (t : (Rect.product n).Obj) where
  obj : ∀ i, i ≤ m → A.X a
  col : ∀ i : Fin m,
    ((G.rect (Ends (obj i.val (Nat.le_of_lt i.isLt)) (obj (i.val+1) i.isLt))).obj t).obj 0

noncomputable def Row.grid (r : M.Row G a m t) :
    M.Grid G a (Rect.block m ((Rect.rho n).obj t)) := ⟨r.obj,r.col⟩

variable (h : d < 4)

noncomputable def encode (r : M.Row G a m t) :
    (((M.select G h).rect a).obj (m,t)).obj 0 :=
  ⟨(r.grid M G).label M G,(r.grid M G).valid M G h⟩

theorem row_one : Function.Injective (M.encode G h (m := m) (t := t) (a := a)) := by
  intro p q e
  have f : p.grid M G = q.grid M G := Grid.injective M G (congrArg Subtype.val e)
  cases p
  cases q
  cases f
  rfl

theorem row_onto (v : (((M.select G h).rect a).obj (m,t)).obj 0) :
    ∃ r, M.encode G h (m := m) (t := t) (a := a) r = v := by
  obtain ⟨p,e,_⟩ := (M.grid_formula G h a (Rect.block m ((Rect.rho n).obj t)) v.val).mp v.property
  exact ⟨⟨p.obj,p.col⟩,Subtype.ext e⟩

noncomputable def readRow (v : (((M.select G h).rect a).obj (m,t)).obj 0) : M.Row G a m t :=
  (M.row_onto G h (m := m) (t := t) (a := a) v).choose

theorem encode_read (v : (((M.select G h).rect a).obj (m,t)).obj 0) :
    M.encode G h (M.readRow G h (m := m) (t := t) (a := a) v) = v :=
  (M.row_onto G h (m := m) (t := t) (a := a) v).choose_spec

theorem read_encode (r : M.Row G a m t) :
    M.readRow G h (m := m) (t := t) (a := a) (M.encode G h r) = r :=
  M.row_one G h (M.encode_read G h _)

end Mark
end Family
end WeakUnits.Cells
