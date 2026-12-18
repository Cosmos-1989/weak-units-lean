module
public import WeakUnits.ConditionalExtension
public import WeakUnits.PartUnion
public import WeakUnits.StrictExtension

@[expose] public section

/-! # Gluing conditional extensions along families of attachments -/
namespace WeakUnits.Theta.Site

open Pasting (Map Simp PartialMap TrivialFibration)
open Pasting.Lifting (Qualified Good)
variable {C : Cat} {G H : SetPre C} {T : Pre C} {A B D : Part G}
  {P : (space A T).obj 0 → Prop} {Q : (space B T).obj 0 → Prop}
  {K : Simp} {U V : Pasting.Sub K}

namespace Attachment
variable {I : Type} {Y : I → SetPre C} {W : ∀ i, Part (Y i)}
  (d : Attachment A B Y W)

theorem conditional (Q : ∀ i, (space (W i) T).obj 0 → Prop)
    (h : ∀ i, ExtendsAt T (W i) (full _) (Q i))
    (m : ∀ i z, P z → Q i (d.sideLabel z i)) : ExtendsAt T A B P := by
  apply ExtendsAt.build d.old
  intro K U V u a b g e
  have fill (i : I) := (h i).lift u (d.sideLabel a i) (d.cellLabel b i)
    (fun x p => m i _ (g x p))
    (Label.ext fun t ht => Label.at_eq e _ ((d.boundary i t).mpr ht))
  let f (i : I) := (fill i).choose
  have ok (i : I) : (f i).restr (top (W i)) = d.sideLabel a i ∧
      (f i).post (test T u) = d.cellLabel b i := (fill i).choose_spec
  obtain ⟨s,hs,_⟩ := d.pushout a f (fun i _ ht => (Label.at_eq (ok i).1 _ ht).symm)
  refine ⟨s,hs.1,?_⟩
  apply Label.ext
  intro x t ht
  by_cases w : A.has t
  · exact (congrArg (fun r => (test T u).app r) (Label.at_eq hs.1 t w)).trans (Label.at_eq e t w)
  obtain ⟨i,t,rfl⟩ := d.cover t ht w
  exact (congrArg (fun r => (test T u).app r) (hs.2 i t)).trans (Label.at_eq (ok i).2 t trivial)

end Attachment

theorem ExtendsAt.union {L : (space (A.inter B) T).obj 0 → Prop}
    (h : ExtendsAt T (A.inter B) B L) (m : ∀ z, P z → L (z.restr (A.fst B))) :
    ExtendsAt T A (A.union B) P := by
  apply ExtendsAt.build (A.left B)
  intro K U V u a b g e
  obtain ⟨r,h,g⟩ := h.lift u (a.restr (A.fst B)) (b.restr (A.right B))
    (fun x v => m _ (g x v)) (congrArg (fun d => Label.restr d (A.fst B)) e)
  obtain ⟨k,l,t⟩ := a.glue r (fun s i j => (Label.at_eq h s ⟨i,j⟩).symm)
  exact ⟨k,l,Label.union_ext
    ((congrArg (fun d => Label.post d (test T u)) l).trans e)
    ((congrArg (fun d => Label.post d (test T u)) t).trans g)⟩

end WeakUnits.Theta.Site
