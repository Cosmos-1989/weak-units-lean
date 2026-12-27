module
public import WeakUnits.DiagramIsomorphisms

@[expose] public section

/-! # The same two relative functors induce an equivalence of ordinary localizations -/

namespace WeakUnits.Ordinary
universe u v
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section

open Rezk.Kan.Selected (on)
open Classical

theorem OnDiagrams.words {G : RelFun C C} (h : OnDiagrams G) (l : List (Edge C)) :
    Nonempty (Bridge (restrict (.identity C) (fun e => e ∈ l)) (restrict G (fun e => e ∈ l))) := by
  let x := l.map Edge.a ++ l.map Edge.b
  obtain ⟨c⟩ := h.selected x.get
  refine ⟨⟨fun a => if v : on (C := C) x.get a then c.iso ⟨a,v⟩ else Classical.choice (h.point a),?_⟩⟩
  intro e k
  have s : on (C := C) x.get e.a :=
    List.mem_iff_get.mp (List.mem_append_left _ (List.mem_map.mpr ⟨e,k,rfl⟩))
  have t : on (C := C) x.get e.b :=
    List.mem_iff_get.mp (List.mem_append_right _ (List.mem_map.mpr ⟨e,k,rfl⟩))
  erw [dite_eq_left s,dite_eq_left t]
  exact c.square (x := ⟨e.a,s⟩) (y := ⟨e.b,t⟩) e.arrow

variable {F : RelFun C D} {Q : RelFun D C} (p : DiagramInverses F Q)
include p

theorem DiagramInverses.faithful (a b : C.Obj) :
    Function.Injective (F.induced.map (a := a) (b := b)) := by
  intro x y
  induction x using Quotient.inductionOn with | _ t =>
  induction y using Quotient.inductionOn with | _ s =>
  intro e
  obtain ⟨L⟩ := p.1.words (edges t ++ edges s)
  apply (L.iso b).cancel
  have u := through_word F Q L t (fun _ h => List.mem_append_left _ h)
  have v := through_word F Q L s (fun _ h => List.mem_append_right _ h)
  exact u.trans ((congrArg (fun k => C.loc.mul (L.iso a).to (Q.induced.map k)) e).trans v.symm)

theorem DiagramInverses.ordinary : Equivalence F.induced := by
  obtain ⟨L⟩ := p.1.words []
  obtain ⟨R⟩ := p.2.global_chain.global.bridge
  refine ⟨fun a b => ⟨p.faithful a b,?_⟩,fun y => ⟨Q.obj y,⟨R.iso y⟩⟩⟩
  apply full_of_composite F.induced Q.induced L.iso _ a b
  have nat {x y : D.Obj} (t : D.loc.Hom x y) :
      D.loc.mul t (R.iso y).to = D.loc.mul (R.iso x).to
        (F.induced.map (Q.induced.map t)) := by
    induction t using Quotient.inductionOn with | _ r =>
    exact through_word Q F R r (fun _ _ => trivial)
  intro x y z
  exact conjugate (A := D.loc) (fun x => F.obj (Q.obj x))
    (fun f => F.induced.map (Q.induced.map f)) R.iso nat z

end
end WeakUnits.Ordinary
