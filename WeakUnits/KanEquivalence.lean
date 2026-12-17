module
public import WeakUnits.VerticalContraction

@[expose] public section

/-! # A Kan fibration is trivial if and only if it is a simplicial homotopy equivalence -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace KanFibration
open Track
variable {p : Map X Y} {a b c : Map K Y} {s : Map Y X}

theorem of_equivalence (k : KanFibration p) (h : HEquiv p) : TrivialFibration p := by
  obtain ⟨s,r,e⟩ := strict_section k h
  obtain ⟨L,v⟩ := contracted r k e
  intro K U V i a b w
  let t : PartialMap (line U) X :=
    ⟨fun x g => L.run (a.val x.1 g) x.2,fun f x g =>
      (congrArg (fun z => L.run z (f.comp x.2)) (a.natural f x.1 g)).trans (L.natural f _ _)⟩
  have onU : along t 0 = (b.post s).restr i :=
    PartialMap.ext fun x g => (L.start _).trans (congrArg s.app (val_eq w x g))
  have over : t.post p = (cylinder b).restr (mono i) :=
    PartialMap.ext fun x g => (v _ _).trans (val_eq w x.1 g)
  obtain ⟨F,m,_,z⟩ := Track.lift k i 0 t (b.post s) (cylinder b) onU over
    (PartialMap.ext fun _ _ => r _)
  exact ⟨along F 1,PartialMap.ext fun x g => (val_eq m (x,const 1 _) g).trans (L.finish _),
    PartialMap.ext fun x g => val_eq z (x,const 1 _) g⟩

theorem trivial_iff (k : KanFibration p) : TrivialFibration p ↔ HEquiv p :=
  ⟨HEquiv.of_trivial,of_equivalence k⟩

end KanFibration
end WeakUnits.Pasting
