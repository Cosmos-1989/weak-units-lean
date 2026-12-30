module
public import WeakUnits.NaturalTopComparison
public import WeakUnits.PairedStrictSpan

@[expose] public section

/-! # Reindexing the lower comparison on the matched four-category -/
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
open PureSite.Term (skeletonOf on_skeleton)
namespace TopPairs
open UpperPaths (Tests extendSpace)
variable (h : LowerPath at₄ P R) (K : ∀ a, SegalFibrant (system 4) (R.obj a))

abbrev inputs := height₄.source (action h K)
abbrev lowerInputs := UpperPaths.skeleton (inputs h K)
abbrev vertices (j : Fin 2) : (maps (inputs h K) R).obj 0 :=
  (Theta.Indexed.project (height₄.proj (((span h K).leg j))) R).app (h.label j)

def prescribed : (maps (lowerInputs h K).source R).obj 1 where
  val a := ((border₄.coord (obj h K a)).skin (Z := R.obj a) (h.path.val a)).map
  natural := by
    intro a b x f s
    let db := border₄.coord (obj h K b)
    let da := border₄.coord (obj h K a)
    obtain ⟨x,rfl⟩ := up_covers s.property.1 ((on_skeleton _).mp s.property).2
    obtain ⟨t,e⟩ := db.onto x s.val
    have v := congrArg (@(on₄ ((action h K).res f)).app _) e
    have w := (comm₃ ((action h K).res f) t).symm.trans v
    refine ((da.skin (Z := R.obj a) (h.path.val a)).congr ((lowerInputs h K).stable f s.property) (da.low _) w.symm).trans ?_
    refine (da.value (Z := R.obj a) (h.path.val a) _).trans ?_
    exact (h.path.natural f t).trans (congrArg ((R.res f).val _).app
      ((db.value (Z := R.obj b) (h.path.val b) t).symm.trans
        ((db.skin (Z := R.obj b) (h.path.val b)).congr (db.low t) s.property e)))

theorem prescribed_ends (j) :
    (Theta.Indexed.project (lowerInputs h K).inclusion R).app (vertices h K j) =
      atEnd (prescribed h K) j := by
  apply Section.ext
  intro a
  apply Site.NatMap.ext
  intro x s
  let d := border₄.coord (obj h K a)
  obtain ⟨x,rfl⟩ := up_covers s.property.1 ((on_skeleton _).mp s.property).2
  obtain ⟨t,k⟩ := d.onto x s.val
  refine (congrArg ((h.label j).val a).app
    ((congrArg (@(on₄ (leg h K j a)).app _) k.symm).trans (comm₃ _ t))).trans ?_
  exact (h.ends a j t).symm.trans (congrArg (fun q =>
    atEnd (X := (R.obj a).obj (up x)) q j) ((d.value (Z := R.obj a) (h.path.val a) t).symm.trans
      ((d.skin (Z := R.obj a) (h.path.val a)).congr (d.low t) s.property k)))

end TopPairs
end
end WeakUnits.Theta.Indexed
