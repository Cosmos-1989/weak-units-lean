module
public import WeakUnits.UniversalLifting
public import WeakUnits.PairedPresentations

@[expose] public section

/-! # An explicit localization test with arbitrary simplicial parameters -/
namespace WeakUnits.Rezk.Kan.MG.Universal
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {F : RelFun C D} {G : RelFun D C}

/-- A complete Segal space under the ordinary nerve. An extension with
prescribed boundary exists exactly for families inverting the marked
arrows. The walking isomorphism tests invertibility of each edge. -/
def Localizes (i : Hom (ordinary C) A) : Prop :=
  Target A ∧
  (∀ {Z : Space.{1} 1}, Target Z → ∀ {T : Space.{0} 0} (U : Part T)
    (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z),
    (tensorMap i U.obj).comp a = (face _ U).comp b → (Along i U a b ↔ Valid b))

theorem Localizes.inverts (e : Localizes i) : InvertsMarks i := by
  let T := time 0
  let U : Part T := ⟨fun _ => True,fun _ _ _ _ => trivial⟩
  let p : Hom (Param A T) A := ⟨fun x => x.1,fun _ _ _ => rfl⟩
  have k := (e.2 e.1 U ((face A U).comp p) ((tensorMap i T).comp p) rfl).mp
    ⟨p,rfl,rfl⟩
  intro x h
  exact (coherent_iff (target.mp e.1)).mp (k x h (Delta.point 0))

theorem Localizes.trivial (e : Localizes i) (d : CSS.Complete Z) :
    Trivial (testMap e.inverts Z) := by
  intro t _ a b r
  let v := b.comp (incl (selected (marks C) Z))
  have l : Lands (selected (marks C) Z) v := fun x => (b.app x).property
  have k : Valid (unpack v) := by
    intro x h z
    apply (coherent_iff d).mpr
    have vr := l z x h 0
    have id₀ : Delta.point (0 : Fin 1) = Delta.ident 0 := Delta.ext fun _ => by omega
    erw [id₀] at vr
    exact vr
  have m : a.comp (restrict i Z) = (incl t.face).comp v :=
    congrArg (fun f => f.comp (incl (selected (marks C) Z))) r
  obtain ⟨p,h,g⟩ := (e.2 (target.mpr d) t.face (unpack a) (unpack v)
    (congrArg unpack m)).mpr k
  refine ⟨enclose p,(congrArg enclose h).trans (enclose_unpack a),?_⟩
  have w := (congrArg enclose g).trans (enclose_unpack v)
  exact Hom.ext fun x => Subtype.ext (app_eq w x)

theorem Localizes.presents (e : Localizes i) : Presents i :=
  ⟨target.mp e.1,e.inverts,fun d => (e.trivial d).invertible⟩

end
end WeakUnits.Rezk.Kan.MG.Universal
