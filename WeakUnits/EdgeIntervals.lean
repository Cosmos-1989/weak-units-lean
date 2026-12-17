module
public import WeakUnits.VertexIntervals

@[expose] public section

/-! # Intervals containing a column retract to the smaller rectangular slice -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Rect
open Support.Ordinal
variable {t u v : D.Obj} {S : Shape C} {l : Nat}

noncomputable section
open Support.Ordinal
variable {a b c : (Intervals F S).Obj} {i : Fin (S.len+1)} {j : Fin S.len}

abbrev AtEdge (F : Index V W) {S : Shape C} (j : Fin S.len) :=
  Bar.fullCat (Intervals F S) (crosses j)

def takeEdge (F : Index V W) {S : Shape C} (j : Fin S.len) :
    Ordinary.Fun (AtEdge F (S := S) j) (Slice.cat F (S.slot j)) where
  obj a := ⟨a.val.val.src.2,columnArrow a.property,column_positive a.property⟩
  map := by
    intro a b g
    exact ⟨g.leg.2,g.mem.2,next_column (a := a.val) (b := b.val) g a.property⟩
  one _ := Slice.To.ext rfl
  mul _ _ := Slice.To.ext rfl

def edgeChart (j : Fin S.len) (t : Slice F (S.slot j)) : (AtEdge F (S := S) j).Obj :=
  ⟨⟨⟨(1,t.src),edge j t.arrow,⟨increasing (fun _ _ => rfl),by
    intro i k u
    obtain rfl := edge_unique j u
    exact t.pos⟩⟩,fun _ _ => rfl⟩,⟨0,hit_edge j t.arrow⟩⟩

def putEdge (F : Index V W) {S : Shape C} (j : Fin S.len) :
    Ordinary.Fun (Slice.cat F (S.slot j)) (AtEdge F (S := S) j) where
  obj := edgeChart j
  map := by
    intro a b g
    exact ⟨(Arrow.ident 1,g.leg),⟨Increasing.ident _,g.mem⟩,
      (up_edge (X := S) (F.map g.leg) j b.arrow).trans (congrArg (edge (X := S) j) g.comm)⟩
  one _ := Slice.To.ext rfl
  mul _ _ := Slice.To.ext rfl

def edgeLeg (h : crosses j a) : Arrow 1 a.val.src.1 :=
  Arrow.shift (col h).val (col h).isLt

theorem edgeLeg_inc (h : crosses j a) : Increasing (edgeLeg h) := increasing fun _ _ => rfl

theorem edgeLeg_move (g : Step a b) (h : crosses j a) :
    (edgeLeg h).comp (direction g) = edgeLeg (next_crosses g h) := by
  apply Arrow.ext
  intro k hk
  exact ((consecutive_leg g) _ _).trans
    ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + k) (pos (consecutive_leg g) (next_col g h)).symm))

theorem edge_triangle (h : crosses j a) :
    mul (uniform (edgeLeg h) (F.map (D.unit a.val.src.2))) a.val.arrow =
      edge (X := S) j (columnArrow h) := by
  erw [F.ident]
  refine Hom.ext (Arrow.ext fun k hk => ?_) ?_
  · exact ((interval a) _ _).trans ((Nat.add_assoc _ _ _).symm.trans
      (congrArg (· + k) (pos (interval a) (hit h)).symm))
  intro i k u v
  obtain rfl := edge_unique j v
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (component (uniform (edgeLeg h) (C.unit (F.obj a.val.src.2))) a.val.arrow (0 : Fin 1) (col h) j
    ⟨Nat.le_refl _,Nat.lt_succ_self _⟩ (hit h) u).trans (C.left (columnArrow h))

def shrink (F : Index V W) {S : Shape C} (j : Fin S.len) :
    Bar.Change (Bar.seq (takeEdge F (S := S) j) (putEdge F j)) (Bar.ident _) where
  val a := ⟨(edgeLeg a.property,D.unit _),⟨edgeLeg_inc _,V.unit _⟩,edge_triangle a.property⟩
  natural := by
    intro a b g
    exact Slice.To.ext (Prod.ext (edgeLeg_move (a := a.val) (b := b.val) g a.property).symm
      ((D.right g.leg.2).trans (D.left _).symm))

theorem exact_edge (F : Index V W) {S : Shape C} (j : Fin S.len) :
    Bar.seq (putEdge F (S := S) j) (takeEdge F j) = Bar.ident _ := rfl

end
end Rect
end Positive
end WeakUnits.Theta
