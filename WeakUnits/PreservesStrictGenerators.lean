module
public import WeakUnits.ReadStrictGenerators

@[expose] public section

/-! # Direct generator tests on the cell functions of a strict diagram -/
namespace WeakUnits.Theta.Indexed.Generation
open Site Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels CellLevel
open Bundle (Total move)
open Native.String (readBead peel)
open Theta.Collapse.Wreath (susp)
noncomputable section
variable {J : Ordinary.Category.{0,0}} {O : J.Obj → Type}
    {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}
theorem generator_iff {B H : Type} {d : Nat} {S : Signature B d} {T : Signature H d}
    {F : FaceMap S T} {U : B → Type} {V : H → Type} (p : Step F (free S U) (free T V))
    (w : B) (x : U w) :
    (∃ j : Sigma V, move p (gen S ⟨w,x⟩) = gen T j) ↔
      ∃ y : V (F.map w), p.val w (includeGen S x) = includeGen T y := by
  constructor
  · rintro ⟨⟨z,y⟩,h⟩
    have e : F.map w = z := (Sigma.mk.inj h).1
    subst z
    exact ⟨y,eq_of_heq (Sigma.mk.inj h).2⟩
  rintro ⟨y,h⟩
  exact ⟨⟨_,y⟩,congrArg (Sigma.mk _) h⟩

def Sends₁ (M : StrictAction (J := J) (fun a => free₁ (E a))) :=
  ∀ {a b} (f : J.Hom a b) w (x : E b w),
    ∃ y : E a ((onObjects (M.res f).obj).next.map w),
      (M.res f).one.val w (includeGen (objects (O b)).next x) = includeGen _ y

theorem preserves₁ (M : StrictAction (J := J) (fun a => free₁ (E a))) :
    Preserves₁ M ↔ Sends₁ M := by
  constructor
  · intro t a b f w x
    obtain ⟨j,h⟩ := t f ⟨w,x⟩
    apply (generator_iff (M.res f).one w x).mp
    exact ⟨j,inj₁ _ ((disk₁ (M.res f) (gen _ ⟨w,x⟩)).symm.trans h)⟩
  · intro t a b f i
    obtain ⟨j,h⟩ := (generator_iff (M.res f).one i.1 i.2).mpr (t f _ i.2)
    exact ⟨j,(disk₁ (M.res f) (gen _ i)).trans (congrArg (cell₁ _) h)⟩

def Sends₂ (M : StrictAction (J := J) (fun a => free₂ (G a))) :=
  ∀ {a b} (f : J.Hom a b) w (x : G b w),
    ∃ y : G a ((M.res f).one.next.map w),
      (M.res f).two.val w (includeGen (PathCode.paths (E b)).next x) = includeGen _ y

theorem preserves₂ (M : StrictAction (J := J) (fun a => free₂ (G a))) :
    Preserves₂ M ↔ Sends₂ M := by
  constructor
  · intro t a b f w x
    obtain ⟨j,h⟩ := t f ⟨w,x⟩
    apply (generator_iff (M.res f).two w x).mp
    exact ⟨j,inj₂ _ ((disk₂ (M.res f) (gen _ ⟨w,x⟩)).symm.trans h)⟩
  · intro t a b f i
    obtain ⟨j,h⟩ := (generator_iff (M.res f).two i.1 i.2).mpr (t f _ i.2)
    exact ⟨j,(disk₂ (M.res f) (gen _ i)).trans (congrArg (cell₂ _) h)⟩

def Sends₃ (M : StrictAction (J := J) (fun a => free₃ (K a))) :=
  ∀ {a b} (f : J.Hom a b) w (x : K b w),
    ∃ y : K a ((M.res f).two.next.map w),
      (M.res f).three.val w (includeGen (free (PathCode.paths (E b)).next (G b)).next x) = includeGen _ y

theorem preserves₃ (M : StrictAction (J := J) (fun a => free₃ (K a))) :
    Preserves₃ M ↔ Sends₃ M := by
  constructor
  · intro t a b f w x
    obtain ⟨j,h⟩ := t f ⟨w,x⟩
    apply (generator_iff (M.res f).three w x).mp
    exact ⟨j,inj₃ _ ((disk₃ (M.res f) (gen _ ⟨w,x⟩)).symm.trans h)⟩
  · intro t a b f i
    obtain ⟨j,h⟩ := (generator_iff (M.res f).three i.1 i.2).mpr (t f _ i.2)
    exact ⟨j,(disk₃ (M.res f) (gen _ i)).trans (congrArg (cell₃ _) h)⟩

end
end WeakUnits.Theta.Indexed.Generation
