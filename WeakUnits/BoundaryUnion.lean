module
public import WeakUnits.AllFaces
public import WeakUnits.NervePushout

@[expose] public section

/-! # A globe boundary is a union of two copies of the previous globe -/
namespace WeakUnits.Theta.GlobeFaces
open Site
variable {C : Cat} {S : Support C} {x z w : C.Obj} (d : GlobeFaces S z w)

theorem belongs (e) (f : C.hom x z) : (S.proper w).has (C.mul f (d.face e)) :=
  (S.proper w).stable f ((S.proper_iff _).mpr (d.misses e))

noncomputable def leg (e : Bool) : NatMap (yo z) (S.proper w).asPre :=
  ⟨fun f => ⟨_,d.belongs e f⟩,fun f g => Subtype.ext (C.assoc f g _)⟩

theorem common : (S.proper z).embed.seq (d.leg false) =
    (S.proper z).embed.seq (d.leg true) :=
  NatMap.ext fun f => Subtype.ext ((d.meet _ _).mpr ⟨rfl,(S.proper_iff _).mp f.property⟩)

variable {K : SetPre C} (p : Bool → NatMap (yo z) K)
    (h : (S.proper z).embed.seq (p false) = (S.proper z).embed.seq (p true))

include h in
theorem identify (a b : Bool) (f g : C.hom x z) (u : C.mul f (d.face a) = C.mul g (d.face b)) :
    (p a).app f = (p b).app g := by
  have pair (i j : C.hom x z) (v : C.mul i (d.face false) = C.mul j (d.face true)) :
      (p false).app i = (p true).app j := by
    obtain ⟨rfl,r⟩ := (d.meet _ _).mp v
    exact congrArg (fun a : NatMap (S.proper z).asPre K =>
      a.app (x := x) ⟨i,(S.proper_iff i).mpr r⟩) h
  cases a <;> cases b
  · exact congrArg (p false).app (S.mono (d.embedded _) u)
  · exact pair _ _ u
  · exact (pair _ _ u.symm).symm
  exact congrArg (p true).app (S.mono (d.embedded _) u)

include h in
theorem pushout :
    ∃ l : NatMap (S.proper w).asPre K, (∀ e, (d.leg e).seq l = p e) ∧
      ∀ l', (∀ e, (d.leg e).seq l' = p e) → l' = l := by
  have rep {x} (f : (S.proper w).asPre.obj x) :=
    d.cover f.val ((S.proper_iff _).mp f.property)
  let val {x} (f : (S.proper w).asPre.obj x) :=
    (p (rep f).choose).app (rep f).choose_spec.choose
  have onLeg {x} (e) (f : C.hom x z) : val ((d.leg e).app f) = (p e).app f :=
    d.identify p h _ _ _ _ (rep ((d.leg e).app f)).choose_spec.choose_spec
  have all {x} (f : (S.proper w).asPre.obj x) : ∃ e, ∃ i, (d.leg e).app i = f := by
    obtain ⟨e,i,v⟩ := rep f
    exact ⟨e,i,Subtype.ext v⟩
  have nat {x y} (a : C.hom x y) (f : (S.proper w).asPre.obj y) :
      val ((S.proper w).asPre.res a f) = K.res a (val f) := by
    obtain ⟨e,i,rfl⟩ := all f
    erw [← (d.leg e).natural,onLeg,onLeg]
    exact (p e).natural _ _
  refine ⟨⟨val,nat⟩,fun e => NatMap.ext (onLeg e),?_⟩
  intro l hl
  apply NatMap.ext
  intro x f
  obtain ⟨e,i,rfl⟩ := all f
  exact (congrArg (fun t => NatMap.app t i) (hl e)).trans (onLeg _ _).symm

end WeakUnits.Theta.GlobeFaces

namespace WeakUnits.Rewriting.Computad
open Theta Collapse
noncomputable def disk₀ : (theta 4).Obj := (theta 4).pt

noncomputable def faces₁ : GlobeFaces (Support.thetaSystem 4) disk₀ disk₁ :=
  (GlobeFaces.highest 0).raise.raise.raise
noncomputable def faces₂ : GlobeFaces (Support.thetaSystem 4) disk₁ disk₂ :=
  (GlobeFaces.highest 1).raise.raise
noncomputable def faces₃ : GlobeFaces (Support.thetaSystem 4) disk₂ disk₃ :=
  (GlobeFaces.highest 2).raise

end WeakUnits.Rewriting.Computad
