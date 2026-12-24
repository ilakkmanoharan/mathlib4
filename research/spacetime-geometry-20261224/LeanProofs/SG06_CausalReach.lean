/-
SG-06: Spatial bridge versus future-directed causal reachability
Classification: Conditional causal reduction + Lean candidate

Define a directed relation of allowed causal steps and a rank nondecreasing along each step. Its transitive closure cannot reach a strictly lower rank. This abstracts a causal obstruction; to apply it to Schwarzschild one must construct a legitimate monotone causal coordinate or use the explicit Kruskal/Penrose causal structure. The result does not identify a rank for actual spacetime. An undirected embedding path does not imply a directed causal path.

Acceptance criteria: Compile induction over reachability; independently justify the causal obstruction for the eternal Schwarzschild metric; do not assert an astrophysical shortcut.
-/
import Std
namespace SG06
inductive Reach {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Reach step a a
  | next {a b c : α} : Reach step a b → step b c → Reach step a c
theorem rank_monotone {α : Type} {step : α → α → Prop}
    (rank : α → Nat) (mono : ∀ a b, step a b → rank a ≤ rank b)
    {a b : α} (p : Reach step a b) : rank a ≤ rank b := by
  induction p with
  | refl => exact Nat.le_refl _
  | next path edge ih => exact Nat.le_trans ih (mono _ _ edge)
theorem no_downward_path {α : Type} {step : α → α → Prop}
    (rank : α → Nat) (mono : ∀ a b, step a b → rank a ≤ rank b)
    {a b : α} (h : rank b < rank a) : ¬ Reach step a b := by
  intro p
  have hp := rank_monotone rank mono p
  omega
#print axioms rank_monotone
#print axioms no_downward_path
/-- Product monotonicity models the two future null coordinates. -/
def nullStep (a b : Int × Int) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

theorem null_coords_monotone {a b : Int × Int} (p : Reach nullStep a b) :
    a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  induction p with
  | refl => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | next path edge ih =>
    exact ⟨Int.le_trans ih.1 edge.1, Int.le_trans ih.2 edge.2⟩

theorem no_exterior_crossing {a b : Int × Int}
    (ha : a.1 < 0 ∧ 0 < a.2) (hb : 0 < b.1 ∧ b.2 < 0) :
    ¬ Reach nullStep a b ∧ ¬ Reach nullStep b a := by
  constructor
  · intro p
    have hm := (null_coords_monotone p).2
    have h1 := ha.2
    have h2 := hb.2
    omega
  · intro p
    have hm := (null_coords_monotone p).1
    have h1 := ha.1
    have h2 := hb.1
    omega

#print axioms null_coords_monotone
#print axioms no_exterior_crossing
end SG06
