module
public import WeakUnits.OuterUnitHoms

@[expose] public section

/-! # Strict maps in rectangular coordinates are fully faithful -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive (inverse back forth)

theorem op_surj (f : (grid n).hom (idx p) (idx q)) : ∃ a : Op p q, op a = f := by
  induction n with
  | zero => cases f; exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨a,e⟩ := ih f.2
    exact ⟨(simplex f.1,a),Prod.ext rfl e⟩

def atShape (f : Hom (view U) (view V)) (p : Shape n) : Map (U.obj (idx p)) (V.obj (idx p)) :=
  (verticalIso U p).inv.thenMap ((onAxis f p).thenMap (verticalIso V p).to)

theorem atShape_natural (f : Hom (view U) (view V))
    (a : (grid n).hom (idx p) (idx q)) (x : (U.obj (idx q)).obj k) :
    (atShape f p).app ((U.act a).app x) =
      (V.act a).app ((atShape f q).app x) := by
  obtain ⟨u,rfl⟩ := op_surj a
  exact (congrArg f.app (view_hor U u x).symm).trans
    ((f.nat _ _ _).trans (view_hor V u (f.app x)))

theorem idx_one {x y : Shape n} (h : idx x = idx y) : x = y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    have t : x.1 = y.1 := congrArg (fun a : Nat × (grid n).Obj => a.1) h
    have v : idx (n := n) x.2 = idx y.2 := congrArg (fun a : Nat × (grid n).Obj => a.2) h
    exact Prod.ext t (ih v)

theorem atShape_unique (f : Hom (view U) (view V)) {t : (grid n).Obj} :
    ∃ r : Map (U.obj t) (V.obj t), ∀ p (e : idx p = t),
      r = e ▸ (atShape f p) := by
  obtain ⟨q,rfl⟩ := idx_surj t
  refine ⟨atShape f q,?_⟩
  intro p e
  cases idx_one e
  rfl

def writeMap (f : Hom (view U) (view V)) : Transform U V where
  val t := (atShape_unique f (t := t)).choose
  natural := by
    intro x y k a z
    obtain ⟨p,rfl⟩ := idx_surj x
    obtain ⟨q,rfl⟩ := idx_surj y
    rw [(atShape_unique f).choose_spec p rfl,(atShape_unique f).choose_spec q rfl]
    exact atShape_natural f a z

theorem write_at (f : Hom (view U) (view V)) (p : Shape n) :
    (writeMap f).val (idx p) = atShape f p :=
  (atShape_unique f).choose_spec p rfl

theorem read_write (f : Hom (view U) (view V)) : readMap (writeMap f) = f :=
  Hom.ext fun {p k} x => congrArg (fun a => Map.app a (m := k) x) (write_at f p)

theorem read_injective {f g : Transform U V} (e : readMap f = readMap g) : f = g := by
  apply Transform.ext
  intro x k t
  obtain ⟨p,rfl⟩ := idx_surj x
  exact congrArg (fun a => Hom.app a (p := p) (k := k) t) e

def Chart.realize (c : Chart X U) (f : Hom X (view V)) : Transform U V :=
  writeMap ((inverse c.iso).comp f)

theorem Chart.square (c : Chart X U) (f : Hom X (view V)) :
    Square c (standard V) f (c.realize f) := by
  intro p k x
  have w := congrArg (fun a => Hom.app a (p := p) (k := k) (c.map.app x))
    (read_write ((inverse c.iso).comp f))
  exact (congrArg f.app (forth c.iso x)).symm.trans w.symm

theorem Square.pointwise {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {q : Transform U V}
    (e : Square c d f q) (w : ∀ p, HEquiv (onAxis f p)) (t) : HEquiv (q.val t) := by
  obtain ⟨p,rfl⟩ := idx_surj t
  apply HEquiv.cancel_left (HEquiv.of_iso (c.simp p))
  have s : (onAxis f p).thenMap (d.simp p).to = (c.simp p).to.thenMap (q.val (idx p)) :=
    Map.ext (fun x => e x)
  rw [← s]
  exact (w p).comp (.of_iso _)

end
end WeakUnits.Tamsamani.Coordinates
