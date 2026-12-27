module
public import WeakUnits.PairedTower

@[expose] public section

/-! # The whole lower path prescribes a boundary at every parallel pair -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}

open PureSite.Term (skeletonOf on_skeleton)

namespace Coordinates
variable {U : SetPre (siteCat n)} {V : SetPre (siteCat (n+1))}
    {Z : Pre (siteCat (n+1))} (d : Coordinates U V)
    (q : NatMap U ((Lower.restrict Z).level k))
    {x : (siteCat (n+1)).Obj} (t : x ≠ (siteCat (n+1)).pt) (v : V.obj x)

def rim : Site.Label ((bound (n+1)).sk x) (Z.level k) where
  val f l := (d.skin (Z := Z) q).val (V.res f v)
    ((on_skeleton _).mpr ⟨source_real f t,(skeleton f t).mp l⟩)
  natural g f l :=
    ((d.skin (Z := Z) q).congr _ ((skeletonOf V).stable g
      ((on_skeleton _).mpr ⟨source_real f t,(skeleton f t).mp l⟩)) (V.comp g f v).symm).trans
        ((d.skin (Z := Z) q).natural g _ _)

theorem rim_at {y : Augmented.Shape (region n)} (f : (siteCat (n+1)).hom (up y) x)
    (s : U.obj (some y)) (a : V.res f v = d.inc s) :
    (d.rim (Z := Z) q t v).val f ((bound _).source f (up_low y)) = q.app s :=
  ((d.skin (Z := Z) q).congr (a.symm ▸ d.low s) (d.low s) a).trans (d.value (Z := Z) q s)

end Coordinates

namespace CellLevel
variable (L : CellLevel n) {A : Four.{0}} {Z : Pre (siteCat (n+1))}

def HasRims (L : CellLevel n) : Prop :=
  ∀ {A : Four.{0}} {Z : Pre (siteCat (n+1))}
    (q : NatMap (L.lo.nerve A) ((Lower.restrict Z).level 1)) (w : L.wall A),
    ∃ r : (space ((bound (n+1)).sk (peak (n+1))) Z).obj 1, ∀ i,
      r.val _ ((bound _).source (L.rim.sides.face i) (up_low _)) = q.app (L.side w i)

theorem from_cell (q : NatMap (L.lo.nerve A) ((Lower.restrict Z).level 1))
    (t : Total (L.layer A)) :
    ∃ r : (space ((bound (n+1)).sk (peak (n+1))) Z).obj 1, ∀ i,
      r.val _ ((bound _).source (L.rim.sides.face i) (up_low _)) = q.app (L.side t.1 i) :=
  ⟨(L.rim.coord A).rim (Z := Z) q (peak_real _) (L.disk t),fun i =>
    (L.rim.coord A).rim_at (Z := Z) q (peak_real _) (L.disk t) _ _ (L.face t i)⟩

def single {X : Type} {d : Nat} (S : Signature X d) : Layer S where
  X _ := Unit
  op _ _ _ := ()
  laws := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem rims₁ : HasRims at₁ := by
  intro A Z q w
  let K : Four.{0} := ⟨A.O,single _,blank _,blank _,blank _⟩
  exact from_cell at₁ (A := K) (Z := Z) q ⟨w,()⟩

theorem rims₂ : HasRims at₂ := by
  intro A Z q w
  let K : Four.{0} := ⟨A.O,A.one,single _,blank _,blank _⟩
  exact from_cell at₂ (A := K) (Z := Z) q ⟨w,()⟩

theorem rims₃ : HasRims at₃ := by
  intro A Z q w
  let K : Four.{0} := ⟨A.O,A.one,A.two,single _,blank _⟩
  exact from_cell at₃ (A := K) (Z := Z) q ⟨w,()⟩

theorem rims₄ : HasRims at₄ := by
  intro A Z q w
  let K : Four.{0} := ⟨A.O,A.one,A.two,A.three,single _⟩
  exact from_cell at₄ (A := K) (Z := Z) q ⟨w,()⟩

end CellLevel

end
end WeakUnits.Theta.Indexed
