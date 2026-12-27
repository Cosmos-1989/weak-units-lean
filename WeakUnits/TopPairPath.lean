module
public import WeakUnits.TopPairSpace

@[expose] public section

/-! # Matching in the common target on a section of the product nerve -/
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
open CellLevel
namespace TopPairs
variable (P : Span B F)
variable {P} (h : LowerPath at₄ P R) {w : (D a).three.Ends}
variable {U : (siteCat 4).Obj} (r : U ≠ (siteCat 4).pt) (t : (nerve₄ (ambient P a)).obj U)

def ends (j : Fin 2) : ((R.obj a).obj U).obj 0 :=
  ((h.label j).val a).app ((on₄ (toSide P a j)).app t)

def rim : Site.Label ((bound 4).sk U) ((R.obj a).level 1) :=
  (border₄.coord (ambient P a)).rim (Z := R.obj a) (h.path.val a) r t

theorem natural {V : (siteCat 4).Obj} (f : (siteCat 4).hom V U) (j) :
    ((R.obj a).act f).app (ends h t j) =
      ends h ((nerve₄ (ambient P a)).res f t) j := by
  refine (((h.label j).val a).natural f ((on₄ (toSide P a j)).app t)).symm.trans ?_
  exact congrArg ((h.label j).val a).app ((on₄ (toSide P a j)).natural f t).symm

theorem runs {V : (siteCat 4).Obj} (f : (siteCat 4).hom V U) (k : low 4 V) :
    Runs (Y := R.obj a) (ends h t) f (lower (Y := R.obj a) (rim h r t) f k) := by
  obtain ⟨y,rfl⟩ := up_covers (source_real f r) k
  let d := border₄.coord (ambient P a)
  obtain ⟨u,e⟩ := d.onto y ((nerve₄ (ambient P a)).res f t)
  intro j
  refine Eq.trans ?_ (natural h t f j).symm
  refine (congrArg (fun z => atEnd (X := (R.obj a).obj (up y)) z j)
    (d.rim_at (Z := R.obj a) (h.path.val a) r t f u e.symm)).trans ?_
  refine (h.ends a j u).trans ?_
  exact congrArg ((h.label j).val a).app ((comm₃ (toSide P a j) u).symm.trans
    (congrArg (on₄ (toSide P a j)).app e))

variable (i : (siteCat 4).hom (peak 4) U) (x : (all P a).X w)
    (e : (nerve₄ (ambient P a)).res i t = cell₄ (ambient P a) ⟨w,x⟩)

include e in
theorem value (j) : ((R.obj a).act i).app (ends h t j) = h.value w j (x j) := by
  refine (natural h t i j).trans ?_
  exact congrArg ((h.label j).val a).app ((congrArg (on₄ (toSide P a j)).app e).trans
    (disk₄ (toSide P a j) ⟨_,x⟩))

include e in
theorem side (l : Bool) :
    lower (Y := R.obj a) (rim h r t) ((siteCat 4).mul (border₄.sides.face l) i)
      (up_low _) = h.trace w l := by
  apply (border₄.coord (ambient P a)).rim_at (Z := R.obj a) (h.path.val a)
    r t _ (side₄ (ambient P a) w l)
  exact ((nerve₄ (ambient P a)).comp (border₄.sides.face l) i t).symm.trans ((congrArg
    ((nerve₄ (ambient P a)).res (border₄.sides.face l)) e).trans
      (faces₄ (ambient P a) ⟨w,x⟩ l))

include e in
theorem criterion : Matched (Y := R.obj a) (ends h t) (rim h r t) i ↔ linked h x := by
  constructor
  · rintro ⟨p,g,k⟩
    exact ⟨⟨x,p,fun j => (g j).trans (value h t i x e j),fun l =>
      (k (border₄.sides.face l) (up_low _)).trans (side h r t i x e l)⟩,rfl⟩
  rintro ⟨s,rfl⟩
  refine ⟨s.edge,fun j => (s.ends j).trans (value h t i s.cell e j).symm,?_⟩
  have b : (boundaryMap (R.obj a)).app s.edge = (bound 4).move i (rim h r t) :=
    border₄.detects fun l => (s.sides l).trans (side h r t i s.cell e l).symm
  exact fun {_} f k => Site.Label.at_eq b f ((bound 4).source f k)

end TopPairs

end
end WeakUnits.Theta.Indexed
