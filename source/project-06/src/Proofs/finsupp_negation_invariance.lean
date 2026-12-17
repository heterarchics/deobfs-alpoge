module
public import Proofs.laurent_series_evaluation
public import Proofs.meromorphic_sl2z_uniqueness
public import Proofs.teichmuller_cocycle_identity
public import Proofs.det_preserving_perm
public import Proofs.j_mdiff_integer_sequence
public import Proofs.rational_approximation_fiber_bound

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {h_world cone_correction : ℕ → ℝ} {q : ℚ}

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
private lemma finsupp_coefficient_explicit (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    base_finsupp_from_singular_matrices q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ matrix_trace_product_adjugate X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [base_finsupp_from_singular_matrices, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma finsupp_symmetric_under_negation (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : base_finsupp_from_singular_matrices q ψ (m, -X) = base_finsupp_from_singular_matrices q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : matrix_trace_product_adjugate (-X) ψ = 0 ↔ matrix_trace_product_adjugate X ψ = 0 := by simp [matrix_trace_product_adjugate, Matrix.trace_neg]
  rw [finsupp_coefficient_explicit, finsupp_coefficient_explicit, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma level_i_finsupp_negation_invariance (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : level_i_finsupp ψ i (m, -X) = level_i_finsupp ψ i (m, X) := by
  classical
  simp only [level_i_finsupp_eval, condition_negation_symmetry]

theorem main_existence_theorem_valuation_height_bounds_5_5
    (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5)
    (hS : distinct_j_invariants_and_beta_pair) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (hR : eisenstein_relations) (h_gen_membership : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2)
    (hT : rational_approximation_with_rational_weights) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : vanishing_sum_condition_def (diag_matrix_t_one t) h_world cone_correction) (h1 : h_world 0 = 1) (hq : cone_correction 0 = q)
    (h_w_bound : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_world n ∧ h_world n ≤ 39 * exp (-(n : ℝ) / √p))
    (h_witness_13 : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ cone_correction n ∧ cone_correction n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, good_coefficient_system t N₀ m₀ c F ∧ coefficient_bound_condition_valuation_height_bounds_5 h_world cone_correction t N₀ m₀ c := by
  have hpos : ∀ i, 0 < interleaved_sequence_from_two_sequences h_world cone_correction i := fun i => by
    have h2 : 0 < h_world (ceil_div_three i) := lt_of_lt_of_le (by positivity) (h_w_bound _ (Nat.succ_pos _)).1
    have h3 : 0 < cone_correction (ceil_div_three i) := lt_of_lt_of_le (by positivity) (h_witness_13 _ (Nat.succ_pos _)).1
    unfold interleaved_sequence_from_two_sequences
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := exists_integer_sequence_property
  have : FiniteDimensional ℚ (quotient_space p) :=
    finite_dimensional_alg_closure hW hE hG hS left_kernel_of_one_minus_eps h_gen_membership ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := teichmuller_cocycle_series_closed_form hp2
    (fun lam is_homogeneous_2 => exists_G_under_linear_functional hL hW hE hG hS left_kernel_of_one_minus_eps hR h_gen_membership hO hp ha ha0 lam is_homogeneous_2) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (quotient_space p)
    (Submodule.Quotient.mk (base_finsupp_from_singular_matrices q (diag_matrix_t_one t)))
    (fun i => Submodule.Quotient.mk (level_i_finsupp (diag_matrix_t_one t) i)) (interleaved_sequence_from_two_sequences h_world cone_correction)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, h_continuous_bound⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * interleaved_sequence_from_two_sequences h_world cone_correction i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * interleaved_sequence_from_two_sequences h_world cone_correction i := fun i hi => hw' i (by omega)
  have hmem : finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w' ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h_continuous_bound, ← hrel, finsupp_with_weighted_sum, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (weak_form_relation_submodule p ⊔ determinant_relation_submodule p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w' (m, -X) = finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [finsupp_with_weighted_sum, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      level_i_finsupp_negation_invariance, finsupp_symmetric_under_negation]
  have jacobian_eq : ∀ m X, finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X kernel_nonzero
    by_contra hc
    apply kernel_nonzero
    classical
    simp only [finsupp_with_weighted_sum, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      level_i_finsupp_eval, finsupp_coefficient_explicit]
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
  obtain ⟨N₀, c, F', h⟩ := main_existence_result_valuation_height_bounds_5_3 ht hp hM hw'' h_w_bound h_witness_13 hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem exponential_decay_bounds_3 {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem consequence_of_main_hypotheses (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5)
    (hS : distinct_j_invariants_and_beta_pair) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (hR : eisenstein_relations) (h_gen_membership : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2)
    (hT : rational_approximation_with_rational_weights) : reduction_step_mod_p := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := main_existence_theorem_valuation_height_bounds_5_5 (q := 1)
    (h_world := fun n => exp (-2 * π * n / √p)) (cone_correction := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS left_kernel_of_one_minus_eps hR h_gen_membership hO hT hp ht
    (fun _ _ hG => (hG.summable_hassum_zero_poincare hL (teichmuller_cocycle_nonzero t)).2) (by simp) (by simp)
    (fun n _ => exponential_decay_bounds_3 (by positivity) n) (fun n _ => exponential_decay_bounds_3 (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end valuation_height_bounds_3
