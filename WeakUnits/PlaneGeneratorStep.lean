module
public import WeakUnits.SuccessivePaths

@[expose] public section

/-! # Natural comparison over the newly adjoined two-cells -/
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
open Cells.Native.Levels View CellLevel
variable {R : Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {M : StrictAction (J := J) (fun a => free₁ (E a))} {P : Span B M}
namespace Stage₂
variable (h : LowerPath at₂ P R.at₂)

abbrev coords (a : J.Obj) := border₂.coord (category h a)

abbrev edges (a : J.Obj) (s : h.Triple a) := s.2.edge

theorem agrees (a) :
    Seeds.Agrees (letters₂ (h.Generator a)) (coords h a) (h.path.val a) (edges h a) border₂ := by
  intro s d
  let x := h.includeAll s
  let p := coords h a
  let q := h.path.val a
  exact (s.2.sides d).trans
    ((p.value (Z := R.at₂.obj a) q (side₂ (category h a) x.1 d)).symm.trans
      ((p.skin (Z := R.at₂.obj a) q).congr
        (p.low (side₂ (category h a) x.1 d)) ((PureSite.Term.on_skeleton
        ((nerve₂ (category h a)).res (border₂.sides.face d) (gen h s))).mpr
          ⟨fun e => (nomatch e),up_low (topShape 1)⟩) (faces₂ (category h a) x d).symm))

theorem coherent (l : ∀ j, h.label j = (B.labelled j).stage₂) :
    Seeds.Coherent (Preserves₂.action (preserves h)) (coords h) h.path (span h).ends₂ (edges h) where
  lower {_ _} f {_} s := comm₁ ((action h).res f) s
  sends f s := ⟨h.send f s,gen_map h f s,rfl⟩
  oldEnds := by
    intro a j x s
    have e := h.ends a j s
    rw [l j] at e
    exact ((B.labelled j).on₂_pull ((span h).leg j) (inc₁ (category h a) s)).trans
      ((congrArg ((B.labelled j).stage₂.val a).app
        (comm₁ (((span h).leg j).val a) s)).trans e.symm)
  newEnds a j s := by
    have e : atEnd s.2.edge j = ((h.label j).val a).app (cell₂ (B.obj j a) (s.2.entry j)) :=
      s.2.ends j
    rw [l j] at e
    exact ((B.labelled j).on₂_pull ((span h).leg j) (gen h s)).trans
      ((congrArg ((B.labelled j).stage₂.val a).app (gen_proj h a j s)).trans e.symm)

theorem extend (H : Common R) (c : ∀ j, (B.labelled j).Covers)
    (l : ∀ j, h.label j = (B.labelled j).stage₂) :
    ∃ w : (maps (height₂.source (action h)) R.at₂).obj 1,
      (∀ j, atEnd w j = (span h).ends₂ j) ∧
      (∀ a {x : Augmented.Shape (region 1)} (s : (height₁.source M |>.obj a).obj (some x)),
        (w.val a).app (inc₁ (category h a) s) = (h.path.val a).app s) ∧
      ∀ a (s : h.Triple a), (w.val a).app (gen h s) = s.2.edge :=
  Seeds.Coherent.extend border₂ (agrees h) ((span h).planes H c (preserves h)) (coherent h l)

end Stage₂

end
end WeakUnits.Theta.Indexed
