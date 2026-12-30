module
public import WeakUnits.LocalColimitLegs

@[expose] public section

/-! # The universal properties of the ordinary presentation colimits -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

def compatibleParts (D : Part P) (c : ∀ i : Fresh B, Site.NatMap (cut D i.label).asPre Q)
    (w : ∀ {i j} (u : (index B).Hom i j), (partMap D u).seq (c j) = c i) :
    System B D Q where
  leg i := (c i).onPart
  equal := by
    intro x i j u f h
    exact congrArg (fun g : Site.NatMap (cut D i.label).asPre Q => g.app (x := x) ⟨f,h⟩) (w u).symm

theorem part_colimit (D : Part P) (c : ∀ i : Fresh B, Site.NatMap (cut D i.label).asPre Q)
    (w : ∀ {i j} (u : (index B).Hom i j), (partMap D u).seq (c j) = c i) :
    ∃ d : Site.NatMap (over B D).asPre Q, (∀ i, (fromPart D i).seq d = c i) ∧
      ∀ e, (∀ i, (fromPart D i).seq e = c i) → e = d := by
  refine ⟨(compatibleParts D c w).desc.map,fun i => Site.NatMap.ext fun _ => rfl,?_⟩
  intro e a
  apply Site.NatMap.ext
  intro x t
  obtain ⟨i,f,rfl⟩ := covers t
  exact congrArg (fun m : Site.NatMap (cut D i.label).asPre Q => m.app (x := x) f) (a i)

def compatible (c : ∀ i : Fresh B, Site.NatMap (yo i.src) Q)
    (w : ∀ {i j} (u : (index B).Hom i j), (transition u).seq (c j) = c i) :
    System B (full P) Q where
  leg i := ⟨fun f _ => (c i).app f,fun p f _ => (c i).natural p f⟩
  equal := by
    intro x i j u f _
    exact congrArg (fun g : Site.NatMap (yo i.src) Q => g.app (x := x) f) (w u).symm

def glue (c : ∀ i : Fresh B, Site.NatMap (yo i.src) Q)
    (w : ∀ {i j} (u : (index B).Hom i j), (transition u).seq (c j) = c i) :
    Site.NatMap (total B) Q :=
  ⟨fun t => (compatible c w).desc.val t trivial,fun f t => (compatible c w).desc.natural f t trivial⟩

theorem total_colimit (c : ∀ i : Fresh B, Site.NatMap (yo i.src) Q)
    (w : ∀ {i j} (u : (index B).Hom i j), (transition u).seq (c j) = c i) :
    ∃ d : Site.NatMap (total B) Q, (∀ i, (fromShape i).seq d = c i) ∧
      ∀ e, (∀ i, (fromShape i).seq e = c i) → e = d := by
  refine ⟨glue c w,fun i => Site.NatMap.ext fun _ => rfl,?_⟩
  intro e a
  apply Site.NatMap.ext
  intro x t
  exact Quot.inductionOn t fun p =>
    congrArg (fun m : Site.NatMap (yo p.atShape.src) Q => m.app (x := x) p.leg) (a p.atShape)

end LocalPair

end WeakUnits.Theta.Attachment
