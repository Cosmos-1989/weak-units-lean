module
public import WeakUnits.QualifiedCancel
public import WeakUnits.LabelSpace
public import WeakUnits.SiteAttachment

@[expose] public section

/-! # Presheaf extension with restrictions on the permitted initial labels -/
namespace WeakUnits.Theta.Site

open Pasting (Map Simp PartialMap TrivialFibration)
open Pasting.Lifting (Qualified Good)
variable {C : Cat} {G H : SetPre C} {T : Pre C} {A B D : Part G}
  {P : (space A T).obj 0 → Prop} {Q : (space B T).obj 0 → Prop}
  {K : Simp} {U V : Pasting.Sub K}

def ExtendsAt (T : Pre C) (A B : Part G) (P : (space A T).obj 0 → Prop) :=
  ∃ i : Below A B, Qualified (select T i) P

theorem Exact.extendsAt (g : Exact T A B) (P) : ExtendsAt T A B P :=
  ⟨g.choose,fun i _ _ _ => g.select_trivial i _ _⟩

theorem ExtendsAt.mono (h : ExtendsAt T A B P) {L : (space A T).obj 0 → Prop}
    (w : ∀ z, L z → P z) : ExtendsAt T A B L :=
  ⟨h.choose,Qualified.mono h.choose_spec w⟩

theorem ExtendsAt.trans (h : ExtendsAt T A B P) (k : ExtendsAt T B D Q)
    (v : ∀ z, P (z.restr h.choose) → Q z) : ExtendsAt T A D P :=
  ⟨Below.trans h.choose k.choose,Qualified.seq (q := select T h.choose) (p := select T k.choose)
    (Qualified.mono k.choose_spec v) h.choose_spec⟩

theorem ExtendsAt.after (h : ExtendsAt T A B P) (k : Exact T B D) : ExtendsAt T A D P :=
  h.trans (k.extendsAt (fun _ => True)) (fun _ _ => trivial)

theorem ExtendsAt.cancel (k : InjectiveFibrant T) (w : Below B D)
    (g : ExtendsAt T A B P) (h : ExtendsAt T A D P)
    (r : ∀ z, Q z → P (z.restr g.choose)) : ExtendsAt T B D Q :=
  ⟨w,Qualified.mono (Qualified.cancel (select_fib k w) g.choose_spec h.choose_spec) r⟩

theorem ExtendsAt.lift (h : ExtendsAt T A B P) (i : Pasting.Below U V)
    (a : Label A (power T V)) (b : Label B (power T U)) (g : Good P a.pack)
    (e : a.post (test T i) = b.restr h.choose) :
    ∃ d : Label B (power T V), d.restr h.choose = a ∧ d.post (test T i) = b := by
  obtain ⟨p,l,r⟩ := h.choose_spec i a.pack g b.pack (congrArg Label.pack e.symm)
  exact ⟨Label.unpack p,congrArg Label.unpack r,congrArg Label.unpack l⟩

theorem ExtendsAt.build (h : Below A B)
    (w : ∀ {K : Simp} {U V : Pasting.Sub K} (i : Pasting.Below U V)
      (a : Label A (power T V)) (b : Label B (power T U)), Good P a.pack →
      a.post (test T i) = b.restr h →
      ∃ d : Label B (power T V), d.restr h = a ∧ d.post (test T i) = b) :
    ExtendsAt T A B P := by
  refine ⟨h,?_⟩
  intro K U V i b g a e
  obtain ⟨p,l,r⟩ := w i (Label.unpack b) (Label.unpack a) g (congrArg Label.unpack e.symm)
  exact ⟨p.pack,congrArg Label.pack r,congrArg Label.pack l⟩

theorem of_evaluate {x : C.Obj} {A : Part (yo x)} {P}
    (g : Qualified (evaluate T A) P) : ExtendsAt T A (full _) P := by
  apply ExtendsAt.build (top A)
  intro K U V i a b l e
  have t := congrArg (fun w => Label.restr w (top A)) b.full_label
  obtain ⟨r,q,m⟩ := g i a.pack l b.point (congrArg Label.pack (t.trans e.symm))
  exact ⟨(yoneda (power T V) r).label,congrArg Label.unpack m,
    (congrArg (fun z => (yoneda (power T U) z).label) q).trans b.full_label⟩

end WeakUnits.Theta.Site
