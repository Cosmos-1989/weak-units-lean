module
public import WeakUnits.HornCorner

@[expose] public section

/-! # The horn criterion for Kan objects and maps over a Kan base -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Horn
variable {i j : Nat}

open PathObject MappingPath
variable {p : Map X Y}

theorem domain (h : Fills p) (l : KanObject Y) : KanObject X := by
  apply PathObject.of_lifts
  intro j K U V u a b r
  have g := (PathObject.test Y).mp l
  have k : TrivialFibration (ev Y j) :=
    Skeleta.trivial_iff.mpr fun n => (lifts _ _).mpr (g _ n)
  obtain ⟨t,w,s⟩ := k u (a.post (paths p)) (b.post p)
    (congrArg (fun z => PartialMap.post z p) r)
  let c : PartialMap V (Fork.obj p (ev Y j)) :=
    ⟨fun x v => ⟨b.val x v,t.val x v,(val_eq s x v).symm⟩,
      fun f x v => Fork.Pair.ext (b.natural f x v) (t.natural f x v)⟩
  obtain ⟨v,w',t'⟩ := endpoint h j u a c (PartialMap.ext fun x e =>
    Fork.Pair.ext (val_eq r _ e) (val_eq w _ e).symm)
  exact ⟨v,w',PartialMap.ext fun x e => congrArg Fork.Pair.fst (val_eq t' x e)⟩

theorem fibration (h : Fills p) (l : KanObject Y) : KanFibration p := by
  intro K U V u i a b z
  obtain ⟨t,w,s⟩ := MappingPath.fibration p (domain h l) l u i
    (a.post (sectionMap p)) b (PartialMap.ext fun x v =>
      (Y.ident _).trans (val_eq z x v))
  let c : PartialMap V (Fork.obj p (ev Y 0)) :=
    ⟨fun x v => ⟨(t.val x v).source,(t.val x v).line,(t.val x v).eq⟩,
      fun f x v => Fork.Pair.ext (congrArg Datum.source (t.natural f x v))
        (congrArg Datum.line (t.natural f x v))⟩
  have e : (a.post (steady X)).post (corner p 0) = c.restr u := by
    apply PartialMap.ext
    intro m x v
    refine Fork.Pair.ext ((X.ident _).trans (congrArg Datum.source (val_eq w x v)).symm) ?_
    refine Eq.trans ?_ (congrArg Datum.line (val_eq w x v)).symm
    exact Map.ext fun t => p.natural t.2 _
  obtain ⟨q,k,d⟩ := endpoint h 0 u (a.post (steady X)) c e
  exact ⟨q.post (ev X 1),PartialMap.ext fun x v =>
    (congrArg (ev X 1).app (val_eq k x v)).trans (X.ident _),
    PartialMap.ext fun x v => (congrArg (ev Y 1).app
      (congrArg Fork.Pair.snd (val_eq d x v))).trans (val_eq s x v)⟩

theorem iff_fills (l : KanObject Y) : KanFibration p ↔ Fills p := ⟨fills,fun h => fibration h l⟩

theorem object_test (X : Simp) :
    KanObject X ↔ ∀ n i, 0 < n → i ≤ n → ∀ a : PartialMap (horn n i) X,
      ∃ b : PartialMap (full (simplex n)) X, b.restr (includeHorn n i) = a := by
  refine ⟨fun h _ _ q l => h _ (anodyne q l),?_⟩
  intro h
  let z : Map X (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  intro K U V
  refine domain (p := z) ?_ (discrete_kan _)
  intro n i q l a b _
  obtain ⟨g,r⟩ := h n i q l a
  exact ⟨g,r,PartialMap.ext fun _ _ => rfl⟩

end Horn
end WeakUnits.Pasting
