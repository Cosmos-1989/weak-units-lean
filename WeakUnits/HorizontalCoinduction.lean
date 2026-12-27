module
public import WeakUnits.LevelwiseInverses

@[expose] public section

/-! # Right adjoint of evaluation at a single horizontal degree -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {A : Space.{u} n} {B : Space.{v} n} {X : Space.{w} (n+1)} {Y : Space.{z} (n+1)}
    {f : Hom X Y}

def matching (m : Nat) (A : Space.{u} n) : Space.{u} (n+1) where
  pt p k := Delta m p.1 → A.pt p.2 k
  res b s x i := A.res b.2 s (x (i.comp b.1))
  ident _ := funext fun _ => A.ident _
  comp b c s t _ := funext fun _ => A.comp b.2 c.2 s t _

def matchMap (m : Nat) (g : Hom A B) : Hom (matching m A) (matching m B) :=
  ⟨fun x i => g.app (x i),fun b s _ => funext fun _ => g.nat b.2 s _⟩

def assign (g : Hom (layer X m) A) : Hom X (matching m A) where
  app x i := g.app ((act X i).app x)
  nat := by
    intro p q k l b s x
    funext i
    have e : (act X i).app (X.res b s x) =
        (layer X m).res b.2 s ((act X (i.comp b.1)).app x) := by
      refine (X.comp (join i (Op.ident p.2)) b (Delta.ident k) s x).trans ?_
      refine Eq.trans ?_ (X.comp (join (Delta.ident m) b.2)
        (join (i.comp b.1) (Op.ident q.2)) s (Delta.ident l) x).symm
      exact congrArg (fun t => X.res (join (i.comp b.1) t) s x)
        ((Op.id_comp b.2).trans (Op.comp_id b.2).symm)
    exact (congrArg g.app e).trans (g.nat b.2 s _)

def take (v : Hom X (matching m A)) : Hom (layer X m) A where
  app x := v.app x (Delta.ident m)
  nat b s x := congrFun (v.nat (join (Delta.ident m) b) s x) (Delta.ident m)

theorem take_assign (a : Hom (layer X m) A) : take (assign a) = a :=
  Hom.ext fun x => congrArg a.app (act_id x)

theorem assign_take (a : Hom X (matching m A)) : assign (take a) = a :=
  Hom.ext fun x => funext fun i => (congrFun (a.nat (join i (Op.ident _)) (Delta.ident _) x)
    (Delta.ident m)).trans (A.ident _)

theorem exchange {g : Hom A B} :
    Tree.Orthogonal (level f m) g ↔ Tree.Orthogonal f (matchMap m g) := by
  constructor
  · intro h a b j
    obtain ⟨w,u,v⟩ := h (take a) (take b) (congrArg take j)
    refine ⟨assign w,?_,(congrArg assign v).trans (assign_take b)⟩
    refine Eq.trans ?_ ((congrArg assign u).trans (assign_take a))
    exact Hom.ext fun x => funext fun i =>
      congrArg w.app (f.nat (join i (Op.ident _)) (Delta.ident _) x).symm
  intro h a b j
  have k : (assign a).comp (matchMap m g) = f.comp (assign b) := by
    refine Eq.trans (congrArg assign j) ?_
    exact Hom.ext fun x => funext fun i =>
      congrArg b.app (f.nat (join i (Op.ident _)) (Delta.ident _) x)
  obtain ⟨w,u,v⟩ := h _ _ k
  exact ⟨take w,(congrArg take u).trans (take_assign a),(congrArg take v).trans (take_assign b)⟩

theorem match_fibre {g : Hom A B} (h : FibreMap g) (m) : FibreMap (matchMap m g) := by
  rintro _ ⟨T,V,i,rfl⟩
  exact (exchange (m := m) (f := incl (tube V i)) (g := g)).mp (h.lift (slice V m) i)

theorem anodyne (h : Anodyne f) (m : Nat) : Anodyne (level f m) :=
  fun k => exchange.mpr (h (match_fibre k m))

end Rows

end
end WeakUnits.Rezk.Kan
