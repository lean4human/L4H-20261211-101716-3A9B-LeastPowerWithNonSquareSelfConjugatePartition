import Mathlib

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let qualifies : YoungDiagram → ℕ → Prop := fun diagram exponent =>
      diagram.card = m ^ exponent ∧
      diagram.transpose = diagram ∧
      (∀ row : ℕ, 0 < diagram.rowLen row →
        ∃ k : ℕ, diagram.rowLen row = m ^ k) ∧
      (∀ column : ℕ, 0 < diagram.transpose.rowLen column →
        ∃ k : ℕ, diagram.transpose.rowLen column = m ^ k) ∧
      ¬ (∃ side : ℕ, ∀ row column : ℕ,
        (row, column) ∈ diagram ↔ row < side ∧ column < side)
    ∃ generated : YoungDiagram,
      (∀ row column : ℕ, (row, column) ∈ generated ↔
        ∃ j : ℕ, j ≤ m ∧ row < m ^ j ∧ column < m ^ (m - j)) ∧
      qualifies generated (m + 1) ∧
      ∀ (exponent : ℕ) (diagram : YoungDiagram),
        qualifies diagram exponent → m + 1 ≤ exponent
