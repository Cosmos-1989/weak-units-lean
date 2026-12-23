module
public import WeakUnits.TamOrigin

@[expose] public section

/-! # The strict tuple subobject is the actual fibre of the vertex map -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Theta.Positive.Rect.Tuple (fixed fixed_iff entry)
open Recursive (inverse back forth)

theorem node (x : (view S).pt (cons m p) k) (i : Fin (m+1)) :
    (view S).res (join (Delta.point i) (Op.ident p)) (Delta.ident k) x =
    ((nodeAt S i).val (idx p)).app x := by
  refine (view_hor S _ x).trans ?_
  exact congrArg (fun a => (S.act (x := (0,idx p)) (y := (m,idx p)) a).app x)
    (Prod.ext rfl (op_ident p))

theorem constant_node (x : (view S).pt (zero (n+1)) 0) (p : Shape n) (k : Nat) :
    (view S).res (join (Delta.ident 0) (Op.drop p)) (Delta.drop k) x =
      (S.obj (0,idx p)).constant (entry S (idx p) (object S x)) k := by
  refine congrArg ((S.obj (0,idx p)).act (Arrow.drop k)) ?_
  exact (congrArg (fun a => ((lane S 0).act (x := idx p) (y := idx (zero n)) a).app x)
    (terminal (op (Op.drop p)) ((grid n).mul ((grid n).last _) (baseMap n)))).trans
      ((lane S 0).comp _ _ x).symm

theorem over_iff (a : Tuple (view S) m) (x : (view S).pt (cons m p) k) :
    Over (view S) a x ↔ (fixed S (names S a) (idx p)).has x := by
  erw [fixed_iff]
  exact ⟨fun h i => (node x i).symm.trans ((h i).trans (constant_node _ p k)),
    fun h i => (node x i).trans ((h i).trans (constant_node _ p k).symm)⟩

def identify (a : Tuple (view S) m) :
    Hom (fibre (view S) a) (view (EF S (names S a))) where
  app x := ⟨x.val,(over_iff a x.val).mp x.property⟩
  nat _ _ _ := Subtype.ext rfl

theorem identify_iso (a : Tuple (view S) m) : Iso (identify a) :=
  fun _ _ => ⟨fun _ _ e => Subtype.ext (show _ from (congrArg (fun w : (view (EF S (names S a))).pt _ _ => w.val) e : _)),
    fun y => ⟨⟨y.val,(over_iff a y.val).mpr y.property⟩,rfl⟩⟩

structure Chart (X : Space.{0} n) (U : Pre (grid n)) where
  map : Hom X (view U)
  iso : Iso map

def standard (U : Pre (grid n)) : Chart (view U) U :=
  ⟨.id _,Recursive.iso_id _⟩

def Chart.list (c : Chart A S) (a : Tuple A m) : Pts S m :=
  names S (fun i => c.map.app (a i))

def Chart.cut (c : Chart A S) (a : Tuple A m) : Chart (fibre A a) (EF S (c.list a)) :=
  ⟨(fibreNat c.map a).comp (identify _),iso_comp (iso_fibreNat c.iso _) (identify_iso _)⟩

def Chart.simp (c : Chart X U) (p : Shape n) : SimpIso (axis X p) (U.obj (idx p)) :=
  SimpIso.seq (Y := axis (view U) p)
    ⟨onAxis c.map p,onAxis (inverse c.iso) p,fun x => forth c.iso x,fun x => back c.iso x⟩
      (verticalIso U p)

end
end WeakUnits.Tamsamani.Coordinates
