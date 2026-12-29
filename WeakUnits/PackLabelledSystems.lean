module
public import WeakUnits.RecoverLabelledValues

@[expose] public section

/-! # All local diagrams of labelled values occur and all their morphisms are recovered -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
variable {P : Condition} {M N R : IndexedFamily B P}
variable {p : J.Obj} (D : Values (B.obj p))

theorem packed_columns (h : Good D) (i : C.Obj) : Columns ((rows D).obj i) := by
  apply (columns_iff (names D i)).mpr
  intro n x
  exact KanFibration.domain (TrivialFibration.kan (recover D ⟨i,n,x⟩).symm.trivial)
    (h.kan ⟨i,n,x⟩)

theorem packed_local (h : Good D) (i : C.Obj) : Local (names D i) := by
  intro m n u x
  let y := ((B.obj p).obj i).act u x
  let a : Cell (B.obj p) := ⟨i,m,y⟩
  let b : Cell (B.obj p) := ⟨i,n,x⟩
  let f : Edge a b := ⟨C.unit i,u,(B.obj p).ident _⟩
  have d : (unpack (raw p D)).res f = restrict (names D i) u (x := x) rfl :=
    Map.ext fun t => Subtype.ext ((raw p D).rows.one _)
  rw [← d]
  apply HEquiv.cancel_left (HEquiv.of_iso (recover D b))
  erw [← recover_natural D f]
  exact (h.localize x u).comp (.of_iso (recover D a))

def pack (h : Good D) : IndexedFamily B LocallyConstant where
  parameter := p
  rows := rows D
  proj := names D
  over := names_over D
  good i := ⟨packed_columns D h i,packed_local D h i⟩

def restored (h : Good D) (x : Cell (B.obj p)) :
    SimpIso (D.obj x) ((unpack (pack D h)).obj x) := recover D x

theorem restored_natural (h : Good D) {x y : Cell (B.obj p)} (f : Edge x y) :
    (D.res f).thenMap (restored D h x).to =
      (restored D h y).to.thenMap ((unpack (pack D h)).res f) :=
  recover_natural D f

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
