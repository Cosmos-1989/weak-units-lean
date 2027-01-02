module
public import Geometry.DirectFullTarget
public import WeakUnits.DiagramWeakDetection
@[expose] public section

namespace WeakUnits.Geometry.DiagramSpan
open WeakUnits.Theta Theta.Positive
open Cells.Algebraic (source)
open Theta.Direct (spaces)
open Ordinary (Relative RelFun Change)
noncomputable section

/-- A common diagram or resolution is allowed to be an arbitrary
simplicial presheaf at each index. -/
abbrev Raw := Rect.Direct.category (C := theta 4) (fun _ => True)

def forgetModels : RelFun (spaces 4) Raw where
  obj X := ⟨X.val,trivial⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ := id

variable {I : Relative.{0,0}}
/-- A comparison into Y is represented by a span, weak at every shape. -/
def Compares (B Y : RelFun I Raw) :=
  ∃ R : RelFun I Raw, Nonempty (Change R B) ∧ Nonempty (Change R Y)

private def reflect : RelFun Raw (spaces 4) where
  obj X := ⟨(Theta.Direct.modelTheory 4).obj X.val, (Theta.Direct.modelTheory 4).model _⟩
  map f := (Theta.Direct.modelTheory 4).map f
  one X := (Theta.Direct.modelTheory 4).map_id X.val
  mul := (Theta.Direct.modelTheory 4).map_seq
  weak f u := (CommonSpan.weak_iff (Theta.Direct.modelTheory 4) _).mpr
    (((Theta.Direct.modelTheory 4).detects f).mp (ObjectKan.weak_inverts (Theta.Direct.modelTheory 4) u))

private def unit (A : RelFun I (spaces 4)) :
    Change A ((A.follow forgetModels).follow reflect) where
  val x := (Theta.Direct.modelTheory 4).unit (A.obj x).val
  natural f := ((Theta.Direct.modelTheory 4).natural (A.map f)).symm
  weak x := by
    let m := Theta.Direct.modelTheory 4
    exact (CommonSpan.weak_iff m _).mpr ((m.unit_iff (m.fibrant (A.obj x).property)).mpr (A.obj x).property)

private theorem link {A : RelFun I (spaces 4)} {Y : RelFun I Raw}
    (h : Compares (A.follow forgetModels) Y) : Ordinary.Zigzag A (Y.follow reflect) := by
  obtain ⟨R,⟨a⟩,⟨b⟩⟩ := h
  exact .join (.step (unit A)) ((Ordinary.Zigzag.join (.rev (.step a)) (.step b)).post reflect)

/-- Proposition 12.3 in the full presheaf presentation. The two resolutions
are arbitrary. The middle diagram and both natural maps are strict. -/
theorem proposition_12_3 :
    ∃ F : RelFun source (spaces 4), Theta.Direct.Labelled F ∧ Tamsamani.DetectsWeak F ∧
    ∀ (J : Relative.{0,0}) (A B : RelFun J source) (Y : RelFun J Raw),
      Compares ((A.follow F).follow forgetModels) Y →
      Compares ((B.follow F).follow forgetModels) Y →
      (∃ (M : RelFun J source) (p : Change M A) (q : Change M B),
        (∀ j, Cells.StrictMap.Weak (p.val j).val ∧ Cells.StrictMap.Weak (q.val j).val) ∧
        ∀ j t, Pasting.WeakMap ((F.map (p.val j)).val t) ∧
          Pasting.WeakMap ((F.map (q.val j)).val t)) ∧
      ∃ (H : RelFun J (spaces 4)) (p : Change H (A.follow F)) (q : Change H (B.follow F)),
        ∀ j t, Pasting.TrivialFibration ((p.val j).val t) ∧
          Pasting.TrivialFibration ((q.val j).val t) := by
  obtain ⟨F,G,l,e,_,_,s,_⟩ := Theta.Direct.strict_theta
  refine ⟨F,l,e,?_⟩
  intro J A B Y a b
  have z := Ordinary.Zigzag.join (link a) (.rev (link b))
  obtain ⟨M,⟨p⟩,⟨q⟩⟩ := (s J A B).mp z
  obtain ⟨H,r,u,d,k⟩ := (Theta.Direct.trivial_spans _ _).mp z
  exact ⟨⟨M,p,q,fun j => ⟨p.weak j,q.weak j⟩,
    fun j t => ⟨F.weak _ (p.weak j) t,F.weak _ (q.weak j) t⟩⟩,
    H,r,u,fun j t => ⟨d j t,k j t⟩⟩

end
end WeakUnits.Geometry.DiagramSpan
