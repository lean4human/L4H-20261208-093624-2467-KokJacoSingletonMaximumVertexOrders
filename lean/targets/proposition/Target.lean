import Mathlib

/-- The entry at a positive index is that vertex's right endpoint. Index zero is unused. -/
def kokEndpointTable : ℕ → Array ℕ
  | 0 => Array.mk [0]
  | n + 1 =>
    let table := kokEndpointTable n
    let indegree := ((Finset.range (n + 1)).filter fun i =>
      1 ≤ i ∧ n + 1 ≤ table[i]!).card
    table.push (2 * (n + 1) - indegree)

def kokRightEndpoint (i : ℕ) : ℕ :=
  (kokEndpointTable i).back!

abbrev KokJacoVertex (n : ℕ) := ↑(Finset.Icc 1 n)

/-- The underlying simple undirected linear Jaco graph on labels 1 through n. -/
def kokJaco (n : ℕ) : SimpleGraph (KokJacoVertex n) where
  Adj v w :=
    (v.val < w.val ∧ w.val ≤ kokRightEndpoint v.val) ∨
    (w.val < v.val ∧ v.val ≤ kokRightEndpoint w.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim
    (fun h' => (Nat.lt_irrefl v.val) h'.1)
    (fun h' => (Nat.lt_irrefl v.val) h'.1)⟩

private instance (n : ℕ) : DecidableRel (kokJaco n).Adj := by
  intro v w
  simp only [kokJaco]
  infer_instance

/-- The labels of all vertices attaining the maximum degree within this finite graph. -/
noncomputable def kokMaximumVertices (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun v : KokJacoVertex n =>
    (kokJaco n).degree v = (kokJaco n).maxDegree).map (Function.Embedding.subtype _)

/-- The proposed order at positive index t is A001950(t+1) minus two. -/
noncomputable def kokShiftedUpperWythoff (t : ℕ) : ℤ :=
  ⌊((t : ℝ) + 1) * Real.goldenRatio ^ 2⌋ - 2

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 3 ≤ n →
    ((kokMaximumVertices n).card = 1 ↔
      ∃ t : ℕ, 1 ≤ t ∧ (n : ℤ) = kokShiftedUpperWythoff t)) ∧
  (∃ order : ℕ → ℕ, ∀ t : ℕ, 1 ≤ t →
    3 ≤ order t ∧ (order t : ℤ) = kokShiftedUpperWythoff t ∧
      (kokMaximumVertices (order t)).card = 1)