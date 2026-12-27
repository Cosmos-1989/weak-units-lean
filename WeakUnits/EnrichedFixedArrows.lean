module
public import WeakUnits.EnrichedMarkedExtension
public import WeakUnits.ChainSegments
public import WeakUnits.HomotopyChange

@[expose] public section

/-! # The full simplicial presheaf mapping space is the strict arrow fibre of the enriched nerve -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open MG (Chain column read ordinary Ids)
open MG.Axis
open Ordinary (Relative RelFun)
open CutMaps.Nerve (ordinal)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {K : Space.{1} 0} {Z : Space.{1} 1}
open MG (Object fixedHom onArrows objectChain segment)
variable {X Y : (diagrams M).Obj}

def asSpace (L : Pasting.Simp) : Space.{0} 0 where
  pt _ := L.obj
  res _ u := L.act (Coordinates.ordinal u)
  ident _ := L.ident _
  comp _ _ _ _ _ := L.comp _ _ _

def vertex (X : (diagrams M).Obj) : Object (strings M) := objectChain (atDegree M 0) X

abbrev maps (X Y : (diagrams M).Obj) := fixedHom (strings M) (vertex X) (vertex Y)

def arrow (X Y : (diagrams M).Obj) :
    Hom (asSpace (X.val.maps Y.val)) (maps X Y) where
  app {p k} t := ⟨segment (A := atDegree M k) (a := X) (b := Y) t,by
    intro i
    rcases MG.two i with rfl|rfl <;> rfl⟩
  nat {_ _ _ l} i s t := Subtype.ext
    (MG.segment_natural (A := atDegree M l) (operator M s) (a := X) (b := Y) t 0).symm

theorem endpoints (w : (maps X Y).pt () k) :
    w.val.point 0 = X ∧ w.val.point 1 = Y :=
  ⟨congrArg (fun t : Chain (atDegree M k) 0 => t.point 0) (w.property 0),
   congrArg (fun t : Chain (atDegree M k) 0 => t.point 0) (w.property 1)⟩

theorem arrow_onto (X Y : (diagrams M).Obj) (w : (maps X Y).pt () k) :
    ∃ t, (arrow X Y).app (p := ()) (k := k) t = w := by
  obtain ⟨h,g⟩ := endpoints w
  cases w with
  | mk w hw =>
    dsimp at h g
    subst X Y
    exact ⟨w.arrow (show (0 : Fin 2) ≤ 1 by decide),Subtype.ext (MG.recover w)⟩

theorem arrow_one (X Y : (diagrams M).Obj) (k) :
    Function.Injective ((arrow X Y).app (p := ()) (k := k)) := by
  intro a b h
  have read {s t : Chain (atDegree M k) 1} (q : s = t) :
      HEq (s.arrow (show (0 : Fin 2) ≤ 1 by decide))
        (t.arrow (show (0 : Fin 2) ≤ 1 by decide)) := by cases q; rfl
  exact eq_of_heq (read (congrArg Subtype.val h))

def recover (X Y : (diagrams M).Obj) :
    Hom (maps X Y) (asSpace (X.val.maps Y.val)) where
  app w := (arrow_onto X Y w).choose
  nat := by
    intro p q k l i s t
    apply arrow_one X Y k
    exact (arrow_onto X Y _).choose_spec.trans
      (((congrArg ((maps X Y).res i s) (arrow_onto X Y t).choose_spec).symm).trans
        ((arrow X Y).nat i s _).symm)

theorem retract (X Y : (diagrams M).Obj) : (arrow X Y).comp (recover X Y) = Hom.id _ :=
  Hom.ext fun _ => arrow_one X Y _ (arrow_onto X Y _).choose_spec

theorem inverse (X Y : (diagrams M).Obj) : (recover X Y).comp (arrow X Y) = Hom.id _ :=
  Hom.ext fun t => (arrow_onto X Y t).choose_spec

theorem respects {f g : Theta.Transform X.val Y.val} (e : Theta.Positive.Related f g) :
    cls (n := 0) (maps X Y) (p := ()) ((arrow X Y).app f.plain) =
      cls (n := 0) (maps X Y) (p := ()) ((arrow X Y).app g.plain) :=
  congrArg (pcMap (n := 0) (arrow X Y) ()) e

end
end WeakUnits.Rezk.Kan.Enriched
