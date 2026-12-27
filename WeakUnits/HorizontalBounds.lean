module
public import WeakUnits.HorizontalAssembly

@[expose] public section

/-! # Reduction of lifting to boundary inclusions with arbitrary inner tests -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {B : Space.{0} (n+1)} {X : Space.{v} (n+1)} {Y : Space.{w} (n+1)}
    {f : Hom X Y} {U : Part B}

def Contains (U V : Part B) := ∀ {p k} {x : B.pt p k}, U.has x → V.has x

def Before (V : Part B) (m : Nat) :=
  ∀ U : Part B, Contains V U → Lower U m → ∀ {p k} (x : B.pt p k), U.has x

def Frames (f : Hom X Y) (m : Nat) :=
  ∀ {T : Space.{0} n} (U : Part T), Lift (frame m U) f

theorem assemble (k : ∀ (b : Hom B Y) (d : Partial (X := X) (B := B)
    (fun x y => f.app y = b.app x)), Contains U (dom d) → (∀ e, d.Le e → e.Le d) →
      ∀ {p k} (x : B.pt p k), (dom d).has x) : Lift U f := by
  intro a b e
  let P : Condition B X := fun x y => f.app y = b.app x
  obtain ⟨d,j,r⟩ := (Partial.start (P := P) U a (fun x => app_eq e x)).maximal
  have w : Contains U (dom d) := fun {_ _ x} t => ⟨_,j ⟨t,rfl⟩⟩
  let v : Hom B X := {
    app := fun x => (k b d w r x).choose
    nat := fun l s x => d.unique (k b d w r _).choose_spec
      (d.stable l s (k b d w r x).choose_spec) }
  exact ⟨v,Hom.ext (fun x => d.unique (k b d w r _).choose_spec (j ⟨x.property,rfl⟩)),
    Hom.ext fun x => d.valid (k b d w r x).choose_spec⟩

theorem from_frames (b : Hom B Y) (h : Frames f m) :
    Stage (B := B) (X := X) (fun x y => f.app y = b.app x) m := by
  intro T U s v e
  obtain ⟨w,j,k⟩ := h U v (s.comp b) (Hom.ext e)
  exact ⟨w,j,fun x => app_eq k x⟩

theorem before (h : ∀ i, i < m → Frames f i) (v : Before U m) : Lift U f := by
  apply assemble
  intro b d s e
  exact v (dom d) s (advance_to d e (fun i l => from_frames b (h i l)))

theorem trivial_of_frames (h : ∀ i, Frames f i) : Trivial f := by
  intro t _
  apply assemble
  intro b d _ e p k x
  exact advance_to d e (m := p.1+1) (fun i _ => from_frames b (h i))
    (p := p.2) (Nat.lt_succ_self _) x

def fixed {T : Space.{0} n} (m : Nat) (U : Part T) : Part (frame m U).obj where
  has x := U.has x.val.2
  stable b s _ h := U.stable b.2 s h

theorem boundary_before {T : Space.{0} n} (m : Nat) (V : Part T) :
    Before (box (Kan.boundary (n+1)) (fixed m V)) m := by
  intro U w h p k x
  rcases x with ⟨s,⟨⟨v,x⟩,d⟩⟩
  change ¬ Onto v ∨ V.has x at d
  by_cases z : V.has x
  · exact w (.inr z)
  obtain ⟨i,l,u,j,t,rfl⟩ := factor (f := v) (d.resolve_right z)
  have e := h l (p := p.2) (k := k) (s,⟨(j,x),.inl t⟩)
  have a := U.stable (join u (Op.ident p.2)) (Delta.ident k) e
  have w : (prod (time (n+1)) (frame m V).obj).res (join u (Op.ident p.2)) (Delta.ident k)
      (s,⟨(j,x),.inl t⟩) = (s,⟨(u.comp j,x),d⟩) :=
    Prod.ext rfl (Subtype.ext (Prod.ext rfl (T.ident x)))
  exact w ▸ a

end Rows

end
end WeakUnits.Rezk.Kan
