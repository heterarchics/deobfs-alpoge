module
public import Proofs.laurent_series_evaluation
public import Proofs.meromorphic_continuation
public import Proofs.gauss_sum_bilinear_form
public import Proofs.det_preserving_perm
public import Proofs.j_mdiff_integer_sequence
public import Proofs.weighted_sum_fiber_valuation_bounds

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private lemma exponential_weight_positive (p i : ℕ) : 0 < exponential_weight_valuation_height_bounds_5 p i := by
  unfold exponential_weight_valuation_height_bounds_5
  split_ifs with h1 h0 <;> first | omega | positivity

section Classes

variable {p : ℕ} [Fact p.Prime]

private lemma condition_negation_symmetry (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : filter_satisfies_on_option ψ i (-X) ↔ filter_satisfies_on_option ψ i X := by
  have det_bound_divisibility : (-X).det = X.det := by simp [Matrix.det_neg]
  have h_lift_preserves_pair : matrix_trace_product_adjugate (-X) ψ = -matrix_trace_product_adjugate X ψ := by simp [matrix_trace_product_adjugate, Matrix.trace_neg]
  have has_deriv_at_smul_single : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [filter_satisfies_on_option, det_bound_divisibility, h_lift_preserves_pair, neg_eq_zero, ne_eq, has_deriv_at_smul_single]

open Classical in
private lemma level_i_finsupp_eval (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    level_i_finsupp ψ i (m, X) = if ceil_div_three i = m ∧ filter_satisfies_on_option ψ i X then 1 else 0 := by
  simp [level_i_finsupp, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma base_finsupp_eval (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    base_finsupp ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ matrix_trace_product_adjugate X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then 1 else 0) := by
  simp [base_finsupp, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma base_finsupp_negation_invariance (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : base_finsupp ψ (m, -X) = base_finsupp ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : matrix_trace_product_adjugate (-X) ψ = 0 ↔ matrix_trace_product_adjugate X ψ = 0 := by simp [matrix_trace_product_adjugate, Matrix.trace_neg]
  rw [base_finsupp_eval, base_finsupp_eval, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma level_i_finsupp_negation_invariance (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : level_i_finsupp ψ i (m, -X) = level_i_finsupp ψ i (m, X) := by
  classical
  simp only [level_i_finsupp_eval, condition_negation_symmetry]

end Classes

theorem opaque_main_theorem_ten_hypotheses (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5)
    (hS : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (hR : theta_cubic_identities) (h_gen_membership : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2)
    (hT : rational_weighted_sum_divisibility) : reduction_step_mod_p := by
  intro p _ t hp ht
  obtain ⟨a, ha0, ha⟩ := exists_integer_sequence_property
  have : FiniteDimensional ℚ (quotient_space p) :=
    finite_dimensional_alg_closure hW hE hG hS left_kernel_of_one_minus_eps h_gen_membership ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := has_sum_quotient_series hL hp2
    (fun lam is_homogeneous_2 => linear_form_annihilator_existence hL hW hE hG hS left_kernel_of_one_minus_eps hR h_gen_membership hO hp ha ha0 lam is_homogeneous_2) ht
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (quotient_space p)
    (Submodule.Quotient.mk (base_finsupp (diag_matrix_t_one t)))
    (fun i => Submodule.Quotient.mk (level_i_finsupp (diag_matrix_t_one t) i)) (exponential_weight_valuation_height_bounds_5 p)
    (exponential_weight_positive p) hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, h_continuous_bound⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, exponential_weight_valuation_height_bounds_5 p i / 2 ≤ (w' i : ℝ) ∧ (w' i : ℝ) ≤ 2 * exponential_weight_valuation_height_bounds_5 p i :=
    fun i hi => hw' i (by omega)
  have hmem : weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w' ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h_continuous_bound, ← hrel, weighted_generating_finsupp, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (weak_form_relation_submodule p ⊔ determinant_relation_submodule p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w' (m, -X) = weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [weighted_generating_finsupp, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      level_i_finsupp_negation_invariance, base_finsupp_negation_invariance]
  have jacobian_eq : ∀ m X, weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X kernel_nonzero
    by_contra hc
    apply kernel_nonzero
    classical
    simp only [weighted_generating_finsupp, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      level_i_finsupp_eval, base_finsupp_eval]
    have hz : ∀ i, ¬(ceil_div_three i = m ∧ filter_satisfies_on_option (diag_matrix_t_one t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ matrix_trace_product_adjugate X (diag_matrix_t_one t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := decompose_even_coefficients_as_modular_form hL heven jacobian_eq hmem
  obtain ⟨N₀, c, F', h⟩ := main_existence_result_valuation_height_bounds_5_2 ht hp hM hw'' hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end valuation_height_bounds_4
