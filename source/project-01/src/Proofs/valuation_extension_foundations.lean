import Proofs.p_basis_jacobian_trace
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
open IntermediateField Filter reduction_valuation_roth Submodule Set
def transcendence_basis_property_foundations_3 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, dual_basis_structure_galois_valuation_descent (k := ℚ) z D) ∧ ∀ z' D, dual_basis_structure_galois_valuation_descent (k := ℚ) z' D → to_matrix D z ≠ 0
def weight_extension_under_galois : Prop := ∀ (E L σ : Type) [Field E] [good_ring E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), dual_basis_structure_galois_valuation_descent (k := ℚ) Z D₀ → dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, transcendental_valuation_approximation_2 ℚ O u → normalized_jacobian_ratio D u ≠ 0 ∧ ∃ u' i D', dual_basis_structure_galois_valuation_descent (k := ℚ) u' D' ∧ derivation_structure_standard_etale_charts (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (to_matrix D' Z * u' i) * normalized_jacobian_ratio D u)
def existence_filter_structure : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → value_group_of_family O x ^ s ≤ value_group_of_family O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def trace_span_power_bound : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (value_group_of_family O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
