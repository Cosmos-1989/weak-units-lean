module
public import WeakUnits.LabelledNaturalMaps

@[expose] public section

/-! # Exact recovery of morphisms of families from natural transformations of their fibres -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
variable {P : Condition} {M N R : IndexedFamily B P}

variable {b : J.Hom M.parameter N.parameter}
  (f : Natural (B.map b) (unpack M) (unpack N))

theorem act_site {l} (a : C.hom i j) (t : ((M.rows.obj j).obj m).obj l) :
    act f (((M.rows.res a).val m).app t) = ((N.rows.res a).val m).app (act f t) := by
  have e := act_op f a (Arrow.ident m) t
  have p : (run M a (Arrow.ident m)).app t = ((M.rows.res a).val m).app t :=
    congrArg ((M.rows.res a).val m).app ((M.rows.obj j).ident t)
  have q : (run N a (Arrow.ident m)).app (act f t) = ((N.rows.res a).val m).app (act f t) :=
    congrArg ((N.rows.res a).val m).app ((N.rows.obj j).ident (act f t))
  rw [p,q] at e
  exact e

theorem act_simplex {l} (u : Arrow m n) (t : ((M.rows.obj i).obj n).obj l) :
    act f (((M.rows.obj i).act u).app t) = ((N.rows.obj i).act u).app (act f t) := by
  have e := act_op f (C.unit i) u t
  have p : (run M (C.unit i) u).app t = ((M.rows.obj i).act u).app t :=
    M.rows.one _
  have q : (run N (C.unit i) u).app (act f t) = ((N.rows.obj i).act u).app (act f t) :=
    N.rows.one _
  rw [p,q] at e
  exact e

def unpackMap (f : Natural (B.map b) (unpack M) (unpack N)) : M.Hom N where
  base := b
  val i :=
    { val := fun m =>
        { app := fun t => act f t
          natural := fun u t => (act_eq f _ (((M.proj i).val m).natural u t)).trans
            (congrArg Subtype.val ((f.val ⟨i,m,((M.proj i).val m).app t⟩).natural u ⟨t,rfl⟩)) }
      natural := fun u t => act_simplex f u t }
  natural a := Transform.ext fun _ _ t => act_site f a t
  over i := Transform.ext fun m _ t =>
    ((f.val ⟨i,m,((M.proj i).val m).app t⟩).app ⟨t,rfl⟩).property

theorem natural_unpackMap : natural (unpackMap f) = f :=
  Natural.ext fun _ => Map.ext fun t => Subtype.ext (act_eq f t.val t.property)

theorem unpackMap_natural (g : M.Hom N) : unpackMap (natural g) = g := rfl

abbrev Arrows (M N : IndexedFamily B P) :=
  Σ b : J.Hom M.parameter N.parameter, Natural (B.map b) (unpack M) (unpack N)

def onMaps (g : M.Hom N) : Arrows M N := ⟨g.base,natural g⟩

theorem fully_faithful (M N : IndexedFamily B P) (t : Arrows M N) :
    ∃ g : M.Hom N, onMaps g = t ∧ ∀ g', onMaps g' = t → g' = g := by
  rcases t with ⟨u,d⟩
  refine ⟨unpackMap d,congrArg (Sigma.mk u) (natural_unpackMap d),?_⟩
  exact fun g e => congrArg (fun t : Arrows M N => unpackMap t.2) e

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
