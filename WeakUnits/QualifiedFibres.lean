module
public import WeakUnits.QualifiedLifting
public import WeakUnits.KanEquivalence

@[expose] public section

/-! # Testing an equivalence on the fibres over allowed vertices -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Lifting
open Track
variable {p : Map X Y} {q : Map Y Z} {i : Below U V}

open Arc (fibre)

theorem lift_fibre (h : Lifts p i) (q : Map Y Z) (z : Z.obj 0) :
    Lifts (onFibre p q z) i := by
  intro a b e
  obtain ⟨r,l,w⟩ := h (a.post (fibre (p.thenMap q) z).incl) (b.post (fibre q z).incl)
    (PartialMap.ext fun t g => congrArg Subtype.val (val_eq e t g))
  have ok {m} (t : K.obj m) (g : V.has t) : (fibre (p.thenMap q) z).has (r.val t g) :=
    (congrArg q.app (val_eq w t g)).trans (b.val t g).property
  exact ⟨⟨fun t g => ⟨r.val t g,ok t g⟩,fun u t g => Subtype.ext (r.natural u t g)⟩,
    PartialMap.ext fun t g => Subtype.ext (val_eq l t g),
    PartialMap.ext fun t g => Subtype.ext (val_eq w t g)⟩

theorem by_fibres {P : Z.obj 0 → Prop} (k : KanFibration p) (h : KanFibration q)
    (c : ∀ z, P z → HEquiv (onFibre p q z)) :
    Qualified p (fun y => P (q.app y)) := by
  apply by_base k h
  intro n z good b v a e
  have e' : TrivialFibration (onFibre p q z) :=
    KanFibration.of_equivalence (fun i u => lift_fibre (k i u) q z) (c z good)
  let r : PartialMap (Skeleta.boundary n) (fibre (p.thenMap q) z).toSimp :=
    ⟨fun t g => ⟨a.val t g,(congrArg q.app (val_eq e t g)).trans (v t)⟩,
      fun u t g => Subtype.ext (a.natural u t g)⟩
  let s : PartialMap (full (simplex n)) (fibre q z).toSimp :=
    ⟨fun t _ => ⟨b.val t trivial,v t⟩,fun u t d => Subtype.ext (b.natural u t d)⟩
  obtain ⟨w,l,d⟩ := e' (Skeleta.attachBoundary n) r s
    (PartialMap.ext fun t g => Subtype.ext (val_eq e t g))
  exact ⟨w.post (fibre (p.thenMap q) z).incl,
    PartialMap.ext fun t g => congrArg Subtype.val (val_eq l t g),
    PartialMap.ext fun t g => congrArg Subtype.val (val_eq d t g)⟩

theorem Qualified.mono {P P' : Y.obj 0 → Prop} (h : Qualified p P)
    (v : ∀ y, P' y → P y) : Qualified p P' :=
  fun i b g => h i b (fun x l => v _ (g x l))

theorem Qualified.seq {P : Z.obj 0 → Prop} (h : Qualified p (fun y => P (q.app y)))
    (k : Qualified q P) : Qualified (p.thenMap q) P := by
  intro K U V i b g a e
  obtain ⟨t,l,r⟩ := k i b g (a.post p) e
  have w : Good (fun y => P (q.app y)) t := fun x z =>
    (congrArg P (val_eq r x z)).mpr (g x z)
  obtain ⟨s,u,v⟩ := h i t w a l.symm
  exact ⟨s,u,(congrArg (fun d => PartialMap.post d q) v).trans r⟩

end Lifting
end WeakUnits.Pasting
