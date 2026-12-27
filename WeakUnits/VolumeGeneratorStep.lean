module
public import WeakUnits.SuccessivePaths

@[expose] public section

/-! # Natural comparison over the newly adjoined three-cells -/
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
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {M : StrictAction (J := J) (fun a => free₂ (G a))} {P : Span B M}
namespace Stage₃
variable (h : LowerPath at₃ P R.at₃)

abbrev coords (a : J.Obj) := border₃.coord (category h a)

abbrev edges (a : J.Obj) (s : h.Triple a) := s.2.edge

theorem agrees (a) :
    Seeds.Agrees (letters₃ (h.Generator a)) (coords h a) (h.path.val a) (edges h a) border₃ := by
  intro s d
  let x := h.includeAll s
  let p := coords h a
  let q := h.path.val a
  exact (s.2.sides d).trans
    ((p.value (Z := R.at₃.obj a) q (side₃ (category h a) x.1 d)).symm.trans
      ((p.skin (Z := R.at₃.obj a) q).congr
        (p.low (side₃ (category h a) x.1 d)) ((PureSite.Term.on_skeleton
        ((nerve₃ (category h a)).res (border₃.sides.face d) (gen h s))).mpr
          ⟨fun e => (nomatch e),up_low (topShape 2)⟩) (faces₃ (category h a) x d).symm))

theorem coherent (l : ∀ j, h.label j = (B.labelled j).stage₃) :
    Seeds.Coherent (Preserves₃.action (preserves h)) (coords h) h.path (span h).ends₃ (edges h) where
  lower {_ _} f {_} s := comm₂ ((action h).res f) s
  sends f s := ⟨h.send f s,gen_map h f s,rfl⟩
  oldEnds := by
    intro a j x s
    have e := h.ends a j s
    rw [l j] at e
    exact ((B.labelled j).on₃_pull ((span h).leg j) (inc₂ (category h a) s)).trans
      ((congrArg ((B.labelled j).stage₃.val a).app
        (comm₂ (((span h).leg j).val a) s)).trans e.symm)
  newEnds a j s := by
    have e : atEnd s.2.edge j = ((h.label j).val a).app (cell₃ (B.obj j a) (s.2.entry j)) :=
      s.2.ends j
    rw [l j] at e
    exact ((B.labelled j).on₃_pull ((span h).leg j) (gen h s)).trans
      ((congrArg ((B.labelled j).stage₃.val a).app (gen_proj h a j s)).trans e.symm)

theorem extend (H : Common R)
    (l : ∀ j, h.label j = (B.labelled j).stage₃) :
    ∃ w : (maps (height₃.source (action h)) R.at₃).obj 1,
      (∀ j, atEnd w j = (span h).ends₃ j) ∧
      (∀ a {x : Augmented.Shape (region 2)} (s : (height₂.source M |>.obj a).obj (some x)),
        (w.val a).app (inc₂ (category h a) s) = (h.path.val a).app s) ∧
      ∀ a (s : h.Triple a), (w.val a).app (gen h s) = s.2.edge :=
  Seeds.Coherent.extend border₃ (agrees h) ((span h).volumes H (preserves h)) (coherent h l)

end Stage₃

end
end WeakUnits.Theta.Indexed
