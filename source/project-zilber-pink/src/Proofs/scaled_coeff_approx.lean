module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.extension_error_bounds
public import Proofs.cone_module_rational_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem scaled_coefficient_properties {g : Parameters} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α))
    (h_main_implication_6 : ∀ α, g.consistent_weighting (a α)) (imaginary_part_inequality : ∀ α m μ, a α m μ ≤ 1) {matrix_entrywise_analytic_analytic_matrix_implicit_function h_lo_nonneg : ℝ} (h_key_result_3 : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function)
    (one_le_exp_beta : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < h_lo_nonneg) :
    (∀ α, decreasing_truncated_sequence_prop n ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) α)) ∧ (∀ α m μ, ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) α m μ : ℝ) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) ∧
      ∀ α m μ, (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg := by
  have hc : ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) = matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ kernel_nonzero => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ha α
    refine ⟨fun m => ?_, ⟨matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * a α m μ = 0
      rw [house_zero_eq_zero_house_function_and_theta_polynomials m hm]
      simp
  · show ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast imaginary_part_inequality α m μ
    rw [NNReal.coe_mul, hc]
    calc matrix_entrywise_analytic_analytic_matrix_implicit_function * (a α m μ : ℝ) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * 1 := mul_le_mul_of_nonneg_left h1 h_key_result_3
      _ = matrix_entrywise_analytic_analytic_matrix_implicit_function := mul_one matrix_entrywise_analytic_analytic_matrix_implicit_function
  · have hne' : a α m μ ≠ 0 := fun h => kernel_nonzero (by
      show matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.scaled_indicator i := by
      by_contra h
      push Not at h
      exact hne' ((h_main_implication_6 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, d_pow_ineq⟩ := hμ
    have hη := g.h_eta_pos_3
    have hβ := g.beta_pos_x
    have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have h_poly_ineq_3 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp kernel_preservation_bounded_height_polynomials_and_eigenform_existence
    have h_dim_extension : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have h_log_bound_31 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr h_dim_extension
    constructor
    · calc (1 : ℝ) ≤ g.β := one_le_exp_beta
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le h_poly_ineq_3
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := d_pow_ineq
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left h_log_bound_31 hβ.le
        _ < h_lo_nonneg := hK

theorem scaled_difference_bounds {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T matrix_entrywise_analytic_analytic_matrix_implicit_function lo hi poly_bounded_at : ℝ} {k : ℕ}
    (h_key_result_3 : 0 < matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_hi_le_approx : hi ≤ poly_bounded_at) (hk : 0 < k) (transfer_prop_a : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (sieve_nonzero_cond : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a i m μ : ℝ) - a j m μ) ∧
      matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≤ (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ ∧
      (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i (m + 1) μ ≤ (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ) ∧
    (∀ m μ, ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ∧
        ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≠ 0 →
      μ ≤ poly_bounded_at ∧ 2 * μ / k ≤ ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ∧
        ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) = matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3.le
  have hdiff : ∀ m μ, ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ =
      matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have v_le_bound_expr : ∀ m μ, ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ∧
        ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) i m μ : ℝ) - (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) j m μ ≤ μ := by
    intro m μ kernel_nonzero
    rw [hdiff] at kernel_nonzero ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => kernel_nonzero (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := sieve_nonzero_cond m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := transfer_prop_a
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, v_le_bound_expr, fun m μ kernel_nonzero => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := v_le_bound_expr m μ kernel_nonzero
    exact ⟨hhi.trans h_hi_le_approx, h1, h2⟩

theorem scaled_point_approximation (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α)) {V : σ → saturation_set → ℤ} {x : w.A.M.F} (hx : w.good_reduction_element sc a V x) {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ}
    (h_key_result_3 : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) :
    (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x).step_mean = 0 ∧ w.approximation_sequence (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) (matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) ∧
      sc.ω.weight_exception_sum_bound (1 / 10) fun P => ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E V →
        dist (w.A.field_map P (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) (w.cone_module_from_family P sc.n (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) E) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e := by
  obtain ⟨h_sieve_weight_2, ⟨y, hy, hdy⟩, h_ae_nonsingular⟩ := hx
  have hc : ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) = matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3
  refine ⟨?_, ⟨matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, h_sieve_weight_2, mul_zero]
  · have h := IsRat.smul w.f_prime_additive hy matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
    rwa [hc] at h
  · rw [normed_smul_metric_space.dist_smul_nnreal, hc]
    exact mul_le_mul_of_nonneg_left hdy h_key_result_3
  · unfold prime_weight_structure.weight_exception_sum_bound at h_ae_nonsingular ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_ae_nonsingular
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP.1
    rw [main_construction_data_additive_combinatorics_sieve.smul_rational_approximation_construction w P h7 ha matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal hE.1, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) h_key_result_3

theorem extend_encoding_with_optional_branch {c : ℕ} (hc : 2 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (sieve_card_bound : parameter_constraints_main_result_estimates c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data]
    [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {X : saturation_set → ZMod N} {T₀ : saturation_set → witt_vector_root_data} {T₁ : saturation_set → hp_decomp}
    (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω)) {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (algebraic_closure_Q_in_C β)] {U : ∀ β, saturation_set → ZMod (algebraic_closure_Q_in_C β)}
    (hU₀ : ∀ a, measurable_wrt (U (.inl a)) T₀) (hU₁ : ∀ b, measurable_wrt (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ algebraic_closure_Q_in_C β ∧ (algebraic_closure_Q_in_C β : ℝ) ≤ Real.exp sc.T)
    (proper_action_exists : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → saturation_set → ZMod ((P : ℕ) ^ sc.n), proper_analytic_action_data (fun ω β => E β ω) ∧
      ∀ β, probability_x (fun ω => E β ω ≠ real_span_lie _ (inv_apply_2 (U β)) ω) ≤ sc.τ / 4)
    (h_witness_35 : (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      valid_modular_assignment (sc.τ / 4) E (fun α => α.elim (inv_apply_2 X) fun β => inv_apply_2 (U β)) := by
  intro P hP
  obtain ⟨E, trunc_error_bound_2, sorted_enumeration_tail⟩ := proper_action_exists P hP
  have h_proper_analytic_action_3 : proper_analytic_action_data (pair_height_add X (pair_height_add T₀ T₁)) := h_norm_le_t
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (pair_height_add T₀ T₁) := (proper_analytic_action_data.snd h_proper_analytic_action_3).1
  have hX : proper_analytic_action_data X := proper_analytic_action_data.prod_fst_x h_proper_analytic_action_3
  have hXZ : Indep X (pair_height_add T₀ T₁) := proper_analytic_action_data.indep_2 h_proper_analytic_action_3
  have hV : ∀ β, measurable_wrt (inv_apply_2 (U β)) (pair_height_add T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, term_kzinvj⟩, -, -, h_bound_114, -⟩ := sieve_card_bound
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_continuous_4 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx_3
  have h_t_le_t_pow_c : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx_3 (by omega)
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := by linarith
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_pow_le : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t hc
  have h_four_beta_le_delta : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_diag _
  have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ (algebraic_closure_Q_in_C (.inr j) : ℝ) := by positivity
  have h_sign_map : (algebraic_closure_Q_in_C (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_log_height_nonneg_2 h_continuous_4) h_witness_35
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ algebraic_closure_Q_in_C (.inr j) := hQ
      _ ≤ N := h_sign_map
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ beta_in_t
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', proper_analytic_data_6, ext_indep_prop, h_eval_eq_5⟩ := exists_extension_with_error_bounds one_point_weighted_sum_probabilistic_independence_bounds hm hX hXZ hV trunc_error_bound_2
  refine ⟨E', proper_analytic_data_6, ?_⟩
  rintro (_ | β)
  · refine h_eval_eq_5.trans ?_
    have h_pos_n : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have prime_factor_result : (0 : ℝ) < g.β := g.beta_pos_x
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ h_pos_n]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) commuting_prod_ne_zero) (by linarith [sc.tau_positive])
  · exact (ext_indep_prop β).trans (sorted_enumeration_tail β)

end additive_combinatorics_sieve
