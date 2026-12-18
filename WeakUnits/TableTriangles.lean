module
public import WeakUnits.TableBinary

@[expose] public section

/-! # Comparison of the realized binary span with the unpinned triangular row -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Tables
open Pasting (discrete)
open Row (ord)
open Unital.Ordinal (Vtx atVertex)
open Unital.Extension.Pin (unitStep pair_cases)
variable {I : Type}

open Assembly (prod productMarks fullProd productMap proj gather stable)
open Assembly.Sums (disc)
open Disks (globes)
open Realization (insert realize send Pointwise)
variable {J : Type} {P : J → Space (site n)} (A : ∀ j, Marking (globes n) (P j))
  (q : I → I → J)

namespace MarkedTable
variable {A q} (D : MarkedTable A q)

open Pasting.Translation (Test hold hold_apply hold_path)
open Pasting.Coordinates (joint)
open Rows (band)
variable {x y z : I} {r t : (theta n).Obj}

def slot (x y : I) (t : (theta n).Obj) :
    SimpIso ((H A q x y).obj t) (band D.objects t x y).toSimp :=
  D.singleBand (Table.two x y) t

def pin (x y : I) (t : (theta n).Obj) : Map ((H A q x y).obj t) (D.table.rows.obj (1,t)) :=
  (D.slot x y t).to.thenMap (band D.objects t x y).incl

theorem unpin (s : Names I 1) (v : ((realize (flags A q s)).obj t).obj m) :
    (D.pin (s 0) (s 1) t).app ((linkIso A q s t).to.app v) = ⟨s,v⟩ := by
  have b : ∃ x y, s = Table.two x y := ⟨_,_,(Table.recover s).symm⟩
  obtain ⟨x,y,rfl⟩ := b
  exact congrArg (Sigma.mk (Table.two x y)) ((linkIso A q _ t).left v)

def tag (x y z : I) (t : (theta n).Obj) : Map ((mid A q x y z).obj t) (D.table.rows.obj (2,t)) :=
  D.table.tag (triple x y z) t

theorem face (s : Names I 2) (u : Face 1 2) (t : (theta n).Obj) :
    (D.table.tag s t).thenMap (act D.table.rows u.val u.property ((theta n).unit t)) =
      ((D.side s u).val t).thenMap (D.pin (sub s u 0) (sub s u 1) t) :=
  Map.ext fun v => (D.table.action (t := t) u s v).trans (D.unpin (sub s u) (t := t)
    (((send (D.cut u s)).val t).app v)).symm

theorem first (x y z : I) (t : (theta n).Obj) :
    (D.tag x y z t).thenMap (Rows.triangle D.table.rows t).fst =
      ((D.fst x y z).val t).thenMap (D.pin x y t) :=
  D.face _ (unitStep (0 : Fin 2)) t

theorem second (x y z : I) (t : (theta n).Obj) :
    (D.tag x y z t).thenMap (Rows.triangle D.table.rows t).snd =
      ((D.snd x y z).val t).thenMap (D.pin y z t) :=
  D.face _ (unitStep (1 : Fin 2)) t

theorem composite (x y z : I) (t : (theta n).Obj) :
    (D.tag x y z t).thenMap (Rows.triangle D.table.rows t).out =
      ((D.out x y z).val t).thenMap (D.pin x z t) :=
  D.face _ across t

theorem move (x y : I) (t : (theta n).Obj) (v : ((H A q x y).obj (theta n).pt).obj 0) :
    (D.pin x y t).app (((H A q x y).act ((theta n).last t)).app v) =
      ((rowAt D.table.rows 1).act ((theta n).last t)).app ((D.pin x y _).app v) :=
  (congrArg (Sigma.mk (Table.two x y))
    ((send (diagonal A q (Table.two x y))).natural ((theta n).last t) v)).trans
      (D.table.act_inner _ _ _).symm

end MarkedTable

end Tables

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
