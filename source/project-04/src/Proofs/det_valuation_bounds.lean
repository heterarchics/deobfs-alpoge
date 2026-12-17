import Proofs.vanishing_factorization
import Proofs.determinant_valuation_bounds
import Proofs.monomial_basis_expansion
import Proofs.subfield_det_nonzero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open MvPolynomial Module reduction_valuation_roth height_chain_conjectures
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem valuation_det_le_product_of_valuations (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := height_chain_conjectures.growth_param_conditions.valuation_det_le_product_of_valuations O A n h
theorem transfer_to_adjoin (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  height_chain_conjectures.growth_param_conditions.transfer_to_adjoin O A hA S t h
theorem valuation_product_det_bound (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := height_chain_conjectures.growth_param_conditions.valuation_product_det_bound O A hA C B t n h hB
theorem ring_hom_det_power_identity [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := height_chain_conjectures.growth_param_conditions.ring_hom_det_power_identity χ M h
theorem greedy_exists [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = value_group_of_family O (y i) := height_chain_conjectures.growth_param_conditions.greedy_exists O hO y

variable {N : ℕ}
theorem eval_matrix_determinant_nonzero {n m : ℕ} (g : Fin n → birational_change L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → finsupp_zmod_p L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, no_vanishing_over_subfield (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  monomial_basis_wronskian_transcendence.eval_matrix_determinant_nonzero g hg hm E z hc hz h
theorem card_multiset_eq_binomial (k : ℕ) : Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N k) = (k + N).choose N :=
  monomial_basis_wronskian_transcendence.card_multiset_eq_binomial k
theorem card_multiset_monotone {k k' : ℕ} (h : k ≤ k') : Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N k) ≤ Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N k') :=
  monomial_basis_wronskian_transcendence.card_multiset_monotone h
theorem card_multiset_bound_8n (n b : ℕ) : Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N (8 * n + b)) ≤ 2 ^ N * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N (4 * n + b)) :=
  monomial_basis_wronskian_transcendence.card_multiset_bound_8n n b
theorem card_multiset_bound_4n (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N (2 * n + b)) ≤ 3 * Fintype.card (bounded_degree_finsupp_subtype_reduction_valuation_roth N (4 * n + b)) :=
  monomial_basis_wronskian_transcendence.card_multiset_bound_4n hN hb
theorem monomial_basis_expansion (k : ℕ) : ∃ μ : Basis (bounded_degree_finsupp_subtype_reduction_valuation_roth N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : birational_change L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  monomial_basis_wronskian_transcendence.monomial_basis_expansion k
theorem basis_from_power_decomposition {s b₀ : ℕ} (Φ : Fin (N + 1) → birational_change L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → birational_change L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (bounded_degree_finsupp_subtype_reduction_valuation_roth N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, factorization_through_basis Φ a ((N + 1) * b₀) (g α) :=
  monomial_basis_wronskian_transcendence.basis_from_power_decomposition Φ hΦ A h a k hk

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
