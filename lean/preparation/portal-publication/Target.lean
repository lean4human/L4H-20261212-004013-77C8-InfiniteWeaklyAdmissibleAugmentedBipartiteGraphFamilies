import Mathlib

def wishpool_target_prop : Prop :=
  ∀ K : ℕ, ∃ m n : ℕ,
    let Cell := Fin m × Fin n
    let TwoEdge := Cell × Cell
    ∃ (one : Finset Cell) (two : Finset TwoEdge),
      let halves : TwoEdge → Finset Cell := fun e => {e.1, e.2}
      let rows : Finset Cell → Finset (Fin m) := fun A => A.image Prod.fst
      let cols : Finset Cell → Finset (Fin n) := fun A => A.image Prod.snd
      let nondegenerate : TwoEdge → Prop := fun e =>
        e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
      let opposite : TwoEdge → Finset Cell := fun e =>
        {(e.1.1, e.2.2), (e.2.1, e.1.2)}
      let occupied : Cell → Prop := fun c => c ∈ one ∨ ∃ e ∈ two, c ∈ halves e
      let cross : Finset Cell → Finset Cell → Finset Cell := fun A B =>
        (rows A).product (cols B) ∪ (rows B).product (cols A)
      let vertexDisjoint : Finset Cell → Finset Cell → Prop := fun A B =>
        Disjoint (rows A) (rows B) ∧ Disjoint (cols A) (cols B)
      let dependency : TwoEdge → TwoEdge → Prop := fun e f =>
        e ∈ two ∧ f ∈ two ∧ nondegenerate e ∧ nondegenerate f ∧ e ≠ f ∧
        (∀ c ∈ opposite e, occupied c) ∧ ∃ c ∈ opposite e, c ∈ halves f
      let simplicity : Prop :=
        (∀ e ∈ two, e.1 ≠ e.2 ∧ Disjoint (halves e) one) ∧
        (∀ e ∈ two, ∀ f ∈ two, e ≠ f → Disjoint (halves e) (halves f))
      let w1 : Prop :=
        ∀ i k : Fin m, ∀ j l : Fin n, i ≠ k → j ≠ l →
          ¬ ((i, j) ∈ one ∧ (i, l) ∈ one ∧ (k, j) ∈ one ∧ (k, l) ∈ one)
      let w2 : Prop :=
        ∀ length : ℕ, 2 ≤ length → ∀ cycle : Fin length → TwoEdge,
          Function.Injective cycle →
          (∀ i : Fin length, dependency (cycle i) (cycle (finRotate length i))) →
          length = 2 ∧
          ∀ i : Fin length, halves (cycle (finRotate length i)) = opposite (cycle i)
      let w2Prime : Prop :=
        ∀ e ∈ two, nondegenerate e → ¬ (∀ c ∈ opposite e, c ∈ one)
      let w3 : Prop :=
        (∀ c ∈ one, ∀ e ∈ two, vertexDisjoint {c} (halves e) →
          ∃ q ∈ cross {c} (halves e), ¬ occupied q) ∧
        (∀ e ∈ two, ∀ f ∈ two, vertexDisjoint (halves e) (halves f) →
          ∃ q ∈ cross (halves e) (halves f), ¬ occupied q)
      let violatesOriginalTwo : Prop :=
        ∃ e ∈ two, nondegenerate e ∧ (∀ c ∈ opposite e, occupied c)
      let violatesOriginalThree : Prop :=
        ∃ e ∈ two, ∃ c : Cell,
          c.1 ∉ rows (halves e) ∧ c.2 ∉ cols (halves e) ∧ occupied c ∧
          (∀ j ∈ cols (halves e), occupied (c.1, j)) ∧
          (∀ i ∈ rows (halves e), occupied (i, c.2))
      2 ≤ n ∧ n ≤ m ∧ K ≤ two.card ∧ simplicity ∧ w1 ∧ w2 ∧ w2Prime ∧ w3 ∧
        (violatesOriginalTwo ∨ violatesOriginalThree)
