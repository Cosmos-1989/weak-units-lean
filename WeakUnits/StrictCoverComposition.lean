module
public import WeakUnits.StrictCoverStability

@[expose] public section

/-! # The class of cellular covers contains identities and is closed under composition -/
namespace WeakUnits.Theta.Indexed.CoversAll
open Cells
variable {A B C : Four.{0}} {p : StrictMap A B} {q : StrictMap B C}

theorem identity (A : Four.{0}) : CoversAll (StrictMap.ident A) where
  obj a := ⟨a,rfl⟩
  one _ x := ⟨x,rfl⟩
  two _ x := ⟨x,rfl⟩
  three _ x := ⟨x,rfl⟩
  four _ := ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩⟩

private theorem onto {X Y Z : Type} {f : X → Y} {g : Y → Z}
    (p : Function.Surjective f) (q : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  intro z
  obtain ⟨y,rfl⟩ := q z
  obtain ⟨x,rfl⟩ := p y
  exact ⟨x,rfl⟩

theorem comp (h : CoversAll p) (k : CoversAll q) : CoversAll (p.seq q) where
  obj := onto (f := p.obj) (g := q.obj) h.obj k.obj
  one a := onto (f := p.one.val a) (g := q.one.val _) (h.one a) (k.one _)
  two a := onto (f := p.two.val a) (g := q.two.val _) (h.two a) (k.two _)
  three a := onto (f := p.three.val a) (g := q.three.val _) (h.three a) (k.three _)
  four a := ⟨fun _ _ e => (h.four a).1 ((k.four _).1 e),onto (f := p.four.val a) (g := q.four.val _) (h.four a).2 (k.four _).2⟩

end WeakUnits.Theta.Indexed.CoversAll
