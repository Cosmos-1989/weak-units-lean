module
public import WeakUnits.WalkFreeThree

@[expose] public section

/-! # The actual homs over a positive many-object computad -/
namespace WeakUnits.Rewriting
open Incidence Cube Axis
variable {P : Rules} {Z : Three P}

/-- Every generating boundary is required to be an honest walk in
the specified graph. The two full sides of a three-generator are
parallel by construction. -/
structure Computad (Z : Three P) where
  graph : Incidence P.Edge
  low : graph.Legal P.sig
  high : graph.Legal Z.shape

namespace Computad
variable (C : Computad Z) {i j k : C.graph.Obj}

abbrev One := Arrow C.graph
abbrev Two (i j : C.graph.Obj) := {a : Cell P // C.graph.Walk i a.src j}
abbrev Top (i j : C.graph.Obj) := {a : Cell3 Z // C.graph.Walk i a.src.src j}
abbrev Enlarged (i j : C.graph.Obj) := {a : Cell Z.enlarged // C.graph.Walk i a.src j}

def input (a : C.Two i j) : C.One := ⟨i,j,_,a.property⟩
def output (a : C.Two i j) : C.One := ⟨i,j,_,(a.val.walk C.low i j).mp a.property⟩

def src (a : C.Top i j) : C.Two i j := ⟨_,a.property⟩
def dst (a : C.Top i j) : C.Two i j :=
  ⟨a.val.dst,by rw [← a.val.parallel.1]; exact a.property⟩

def id₂ (p : C.One) : C.Two p.src p.dst := ⟨Cell.id p.word,p.walk⟩
def id₃ (p : C.Two i j) : C.Top i j := ⟨Cell3.id p.val,p.property⟩

def horizontal₂ (a : C.Two i j) (b : C.Two j k) : C.Two i k :=
  ⟨a.val.tensor b.val,by rw [Cell.src_tensor]; exact a.property.append b.property⟩
noncomputable def vertical₂ (a b : C.Two i j) (e : C.output a = C.input b) : C.Two i j :=
  ⟨a.val.seq b.val,by rw [Cell.src_seq (show a.val.dst = b.val.src from congrArg Arrow.word e)]
                      exact a.property⟩
noncomputable def horizontal₃ (a : C.Top i j) (b : C.Top j k) : C.Top i k :=
  ⟨horizontal.lower a.val b.val,by
    rw [src_lower (hfit _ _)]
    change C.graph.Walk _ (a.val.src.tensor b.val.src).src _
    rw [Cell.src_tensor]; exact a.property.append b.property⟩
noncomputable def vertical₃ (a b : C.Top i j)
    (e : C.output (C.src a) = C.input (C.src b)) : C.Top i j :=
  ⟨vertical.lower a.val b.val,by
    have h : a.val.src.dst = b.val.src.src := congrArg Arrow.word e
    rw [src_lower (d := vertical) h]
    change C.graph.Walk _ (a.val.src.seq b.val.src).src _
    rw [Cell.src_seq h]; exact a.property⟩
noncomputable def sequence (a b : C.Top i j) (e : C.dst a = C.src b) : C.Top i j :=
  ⟨a.val.seq b.val,by
    rw [Cell3.src_seq (show a.val.dst = b.val.src from congrArg Subtype.val e)]
    exact a.property⟩

theorem top_factors {a b : Cell3 Z} (e : a.dst = b.src) :
    C.graph.Walk i (a.seq b).src.src j ↔
      C.graph.Walk i a.src.src j ∧ C.graph.Walk i b.src.src j := by
  rw [Cell3.src_seq e,← e,← a.parallel.1,and_self]

theorem vertical_factors {a b : Cell3 Z} (e : vertical.Fits a.src b.src) :
    C.graph.Walk i (vertical.lower a b).src.src j ↔
      C.graph.Walk i a.src.src j ∧ C.graph.Walk i b.src.src j := by
  rw [src_lower e]
  change C.graph.Walk _ (a.src.seq b.src).src _ ↔ _
  have t : a.src.dst = b.src.src := e
  rw [Cell.src_seq t,← t,← a.src.walk C.low,and_self]

theorem horizontal_factors (a b : Cell3 Z) :
    C.graph.Walk i (horizontal.lower a b).src.src k ↔
      ∃ j, C.graph.Walk i a.src.src j ∧ C.graph.Walk j b.src.src k := by
  rw [src_lower (hfit _ _)]
  change C.graph.Walk _ (a.src.tensor b.src).src _ ↔ _
  rw [Cell.src_tensor,Incidence.Walk.append_iff]

theorem horizontal_vertex {a : Cell3 Z} {j j' : C.graph.Obj}
    (s : C.graph.Walk i a.src.src j) (t : C.graph.Walk i a.src.src j') : j = j' :=
  s.dst_eq t

abbrev Simple (i j : C.graph.Obj) := {a : C.Top i j // a.val.Discrete}

noncomputable def flatMap (a : C.Simple i j) : C.Enlarged i j :=
  ⟨flatten ⟨a.val.val,a.property⟩,by rw [flat_src]; exact a.val.property⟩

noncomputable def expand (a : C.Enlarged i j) : C.Simple i j :=
  ⟨⟨(raiseArrow a.val).val,by rw [raise_src,Fill.src_act]; exact a.property⟩,
    (raiseArrow a.val).property⟩

theorem flat_expand (a : C.Enlarged i j) : C.flatMap (C.expand a) = a :=
  Subtype.ext (flatten_raise _)

theorem expand_flat (a : C.Simple i j) : C.expand (C.flatMap a) = a := by
  have e := congrArg Subtype.val (raise_flatten ⟨a.val.val,a.property⟩)
  exact Subtype.ext (Subtype.ext e)

theorem elimination (D : Display3 C.graph Z) (F : WalkValues3 D) :
    ∃ L, F.ExtendsOn L ∧ ∀ K, F.ExtendsOn K → K = L := F.extension

end Computad
end WeakUnits.Rewriting
