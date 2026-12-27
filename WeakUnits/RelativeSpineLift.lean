module
public import WeakUnits.SegalInnerHorns

@[expose] public section

/-! # Lifting a relative diagram by attaching a missing face -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
open CSS (row rowMap spine)
open Rows (skip)
variable {m n k : Nat} {X : Space.{u} 1} {Y : Space.{v} 1}
    {p : Hom X Y} {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}

def InnerLifts (p : Hom X Y) :=
  ∀ {n : Nat} (i : Fin (n+1)), 0 < i.val → i.val < n → Lift (horn i) p

theorem Attach.descend (a : Attach A B c S) (h : Lift B p) (l : Lift S p) : Lift A p := by
  intro f g e
  obtain ⟨t,u,v⟩ := a.square.lift (p := p) l f ((incl B).comp g) e
  obtain ⟨w,r,s⟩ := h t g v
  exact ⟨w,(congrArg (Hom.comp a.earlier) r).trans u,s⟩

theorem lift_all (h : ∀ {q : Shape 1} {k} (d : Delta q.1 n),
    A.has (p := q) (k := k) d) : Lift A p := by
  intro f g e
  let t : Hom (row n) A.obj := ⟨fun x => ⟨x,h x⟩,fun _ _ _ => rfl⟩
  exact ⟨t.comp f,rfl,congrArg (Hom.comp t) e⟩

theorem all_other (h : InnerLifts p) (i : Fin (n+1)) {J : Fin (n+1) → Prop}
    (e : ∀ j, j ≠ i → J j) (v : ¬ J i) : Lift (thick i J) p := by
  by_cases l : 0 < i.val
  · by_cases r : i.val < n
    · have w : thick i J = horn i := by
        apply part_ext
        intro q k t
        constructor
        · rintro ((b|b)|⟨j,y,z⟩)
          · exact ⟨Fin.last n,Ne.symm (Fin.ne_of_lt r),fun u =>
              Nat.ne_of_lt (Nat.lt_of_le_of_lt (b u) r)⟩
          · exact ⟨0,Fin.ne_of_lt l,fun u => Nat.ne_of_gt (Nat.lt_of_lt_of_le l (b u))⟩
          exact ⟨j,by rintro rfl; contradiction,z⟩
        rintro ⟨j,y,z⟩
        exact .inr ⟨j,e j y,z⟩
      rw [w]
      exact h _ l r
    exact lift_all fun _ => .inl (.inl fun _ => by omega)
  exact lift_all fun _ => .inl (.inr fun _ => by omega)

theorem expand_face (j : Fin (n+2)) (J : Fin (n+2) → Prop) (v : ¬ J j) :
    without (fun a => J a ∨ a = j) j = J := by
  funext k
  apply propext
  constructor
  · rintro ⟨r|rfl,e⟩
    · exact r
    contradiction
  exact fun h => ⟨.inl h,by rintro rfl; contradiction⟩

end
end WeakUnits.Rezk.Kan.MG.Inner
