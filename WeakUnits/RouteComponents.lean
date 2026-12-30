module
public import WeakUnits.NerveHomology
public import WeakUnits.Obstruction
public import WeakUnits.SimplicialComponents

@[expose] public section

/-! # Zigzags and components in the nerve of a small category -/
namespace WeakUnits.Bar.RouteComponents
open Obstruction Pasting
variable {J : Ordinary.Category.{0,0}} {x y : J.Obj}

def first (x : (nerve J).obj 0) := x.obj 0 (Nat.zero_le _)

theorem to_route {a b : (nerve J).obj 0} (e : Components.Path (nerve J).edges a b) :
    Nonempty (Route J.Hom (first a) (first b)) := by
  induction e with
  | step h =>
    obtain ⟨s,rfl,rfl⟩ := h
    exact ⟨.next .start (s.hom 0 1 (by decide) (by decide))⟩
  | rev _ ih =>
    obtain ⟨r⟩ := ih
    exact ⟨backtrack r .start⟩
  | concat _ _ ih jh =>
    obtain ⟨r⟩ := ih
    obtain ⟨s⟩ := jh
    exact ⟨backtrack (backtrack s .start) r⟩

def component (x : J.Obj) := (nerve J).cls (String.const x 0)

theorem edge_equal (e : J.Hom x y) : component x = component y :=
  Quotient.sound (Components.Path.step (G := (nerve J).edges) ⟨Integral.edge e,rfl,rfl⟩)

theorem equal_iff : component x = component y ↔ Nonempty (Route J.Hom x y) := by
  refine ⟨fun e => to_route (J := J) (Quotient.exact e),fun ⟨r⟩ => ?_⟩
  induction r with
  | start => rfl
  | next r e ih => exact (ih ⟨r⟩).trans (edge_equal e)
  | prev r e ih => exact (ih ⟨r⟩).trans (edge_equal e).symm

theorem onto (c : (nerve J).components) : ∃ x, component x = c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    have e : String.const (first (J := J) a) 0 = a := by
      refine String.ext (fun i h => ?_) (fun i j h k => ?_)
      · obtain rfl := Nat.eq_zero_of_le_zero h
        rfl
      · obtain rfl := Nat.eq_zero_of_le_zero k
        obtain rfl := Nat.eq_zero_of_le_zero h
        exact heq_of_eq (a.unit 0 _).symm
    exact ⟨_,congrArg (nerve J).cls e⟩

end WeakUnits.Bar.RouteComponents
