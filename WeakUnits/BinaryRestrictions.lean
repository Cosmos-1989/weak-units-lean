module
public import WeakUnits.BinaryOperations

@[expose] public section

variable {width : Nat}

/-! # Boundary data and their forced restriction to homs -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < width}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}
open NamedColumn (V Column Chart)
variable {R : Type} {U : Signature R d width} {Z : Layer U} {K : System Z.next (site n)}
    {F : FamilyOf (n := n+1) (extend h K)} {z : R}

namespace Binary
open Assembly (pairMarks)

theorem bead_injective {t : (theta n).Obj} {e : A.Ends} :
    Function.Injective (String.bead (N := N) (x := t) (b := e)) := by
  intro u v h
  have k : (⟨e,u⟩ : Σ b, (N.atShape t).X b) = ⟨e,v⟩ := congrArg (String.readBead N t) h
  exact eq_of_heq (Sigma.mk.inj k).2

structure Rules (w : Op (n := n+1) (extend h N) a (extend h N') b (extend h K) z) where
  obj : A.X a → A'.X b → Z.X z
  hom : ∀ x x' y y', Op N (bd x x') N' (bd y y') K (bd (obj x y) (obj x' y'))
  atObj : ∀ x y, w (theta (n+1)).pt (String.point N x) (String.point N' y) =
      String.point K (obj x y)
  atEdge : ∀ x x' y y' t (u : Cells.Hom (N.atShape t) x x') (v : Cells.Hom (N'.atShape t) y y'),
      w (susp t) (String.bead (N := N) (x := t) u) (String.bead (N := N') (x := t) v) =
      String.bead (N := K) (x := t) (hom x x' y y' t u v)

variable {w : Op (n := n+1) (extend h N) a (extend h N') b (extend h K) z}
    (r : Rules w) {f : Marking.Hom (pairMarks (D a) (E b)) (F z)} (c : Computes f w)
    (x x' : A.X a) (y y' : A'.X b)

include c in
theorem Rules.edges (t) (u : Cells.Hom (N.atShape t) x x') (v : Cells.Hom (N'.atShape t) y y') :
    (f.map.val (susp t)).app (m := 0)
        (String.bead (N := N) (x := t) u,String.bead (N := N') (x := t) v) =
      String.bead (N := K) (x := t) (r.hom x x' y y' t u v) :=
  (c _ _ _).trans (r.atEdge _ _ _ _ _ _ _)

def Rules.onHom (c : Computes f w) (x x' : A.X a) (y y' : A'.X b) :
    Marking.Hom (pairMarks (down D (bd x x')) (down E (bd y y')))
      (down F (bd (r.obj x y) (r.obj x' y'))) where
  map :=
    { val t := Pasting.onDiscrete (fun v : Cells.Hom (N.atShape t) x x' ×
          Cells.Hom (N'.atShape t) y y' => r.hom x x' y y' t v.1 v.2)
      natural := by
        rintro s t m g p ⟨u,v⟩
        apply bead_injective (N := K) (t := s)
        have a := f.map.natural (n := 0) (Strings.up g) (up_mem p)
          (String.bead (N := N) (x := t) (b := bd x x') u,
            String.bead (N := N') (x := t) (b := bd y y') v)
        exact (r.edges c x x' y y' s _ _).symm.trans
          ((congrArg ((f.map.val (susp s)).app (m := 0))
            (Prod.ext (String.up h (N := N) (b := bd x x') u g p).symm
              (String.up h (N := N') (b := bd y y') v g p).symm)).trans
            (a.trans ((congrArg (fun k => String.along h (Strings.up g) (up_mem p) k)
              (r.edges c x x' y y' t u v)).trans (String.up h (N := K) _ g p)))) }
  keep i t q := (congrArg ((F z).has i.succ) (r.edges c x x' y y' _ t.1 t.2)).mp
    (f.keep i.succ _ q)

end Binary

end Native.Labels
end
end WeakUnits.Cells
