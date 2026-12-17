module
public import Proofs.weighted_sum_sieve_data
public import Proofs.symplectic_diophantine_approx
public import Proofs.close_point_constraints
public import Proofs.diophantine_height_inequality
public import Proofs.rat_integral_functional
public import Proofs.weighted_prime_exception_bound

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.divisor_existence_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

theorem divisor_triple_injective {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {m : ℕ} (D₁ D₂ : matrix_step_filtration_foundations.matrix_step_function_data_structure M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem energy_increase_at_new_point (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D)
    (h3 : 3 * τ ≤ tau_val)
    {t : ℝ} (height_eq_one_when_in_ring : 1 ≤ t) (ht : t ≤ homogeneous_approximation) {Θ : Type} [Fintype Θ] (Z : product_finite_type → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : probability_x (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ tau_val / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_2 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, measurable_wrt (V (some γ)) Z) :
    ∃ y : w.W.M.F, is_step_function_matrix_step_filtration_foundations y (ceiling_w_squared_T_squared homogeneous_approximation T) ∧ dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
      norm_from_origin y ^ 2 ≤ error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ h_step_filtration : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M (k + 1), (∀ v : Fin k, h_step_filtration.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_step_filtration.z v.castSucc = D.z v) → (∀ v : Fin k, h_step_filtration.R v.castSucc = D.R v) →
        h_step_filtration.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint L) → h_step_filtration.z (Fin.last k) = y →
        h_step_filtration.R (Fin.last k) = ceiling_w_squared_T_squared homogeneous_approximation T →
        2 * k * weighted_sum_with_integral n b j approximation_step_frobenius_approximation_convergence A₀ t -
            error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          norm_from_origin (h_step_filtration.mk_step_function_data.support_pair (0, 1)) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have transition_matrix_existence : 0 < k := by have := hI.hk; omega
  have h_k_le_d : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have epsilon_minus_one_mem : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have h_e1_nonneg : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (hI.almost_every ⟨0, transition_matrix_existence⟩) epsilon_minus_one_mem
    obtain ⟨E, hE⟩ := hI.evasion_condition P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, h_deriv_approx, hny⟩ := existence_of_close_point_with_constraints w hI.hT hI.homogeneous_approx_bound hI.supported_by_k_3 height_eq_one_when_in_ring ht Z one_point_weighted_sum_probabilistic_independence_bounds hΘ
  have h_error_bound_5 : 0 ≤ error_term_bound_additive_combinatorics_sieve homogeneous_approximation T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold error_term_bound_additive_combinatorics_sieve entropy_growth_bound; positivity
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := by linarith [hI.homogeneous_approx_bound]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold error_bound_expression_additive_combinatorics_sieve
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * homogeneous_approximation * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro h_step_filtration h_g_d_bound h_fixed_point_3 h_nm hgl h_eval_vanishes radius_bound
  have approx_bound_2 := hI.approx_bound_2
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (homogeneous_approximation * T)]
  have hB0 : 0 ≤ B := (additive_combinatorics_sieve.Field.Ext.functional_nonneg _ (hI.hfin ⟨0, transition_matrix_existence⟩)).trans (hI.hD ⟨0, transition_matrix_existence⟩)
  have h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (ceiling_w_squared_T_squared homogeneous_approximation T : ℝ) ≤ R := by
    unfold ceiling_w_squared_T_squared
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ homogeneous_approximation ^ 2 * T ^ 2 by positivity)
    linarith
  have h_height_sum_le_r : w.rat_integral_def y ≤ R := by linarith
  obtain ⟨E₁, h_degree_shift_eq, h_degree_shift_eq_2, h_z_agrees, h_fourth_component_8, h_e1_property, last_component_11, h_extra_28⟩ :=
    existence_of_extended_approx_with_density_bound w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.nonvanishing_log_representation hI.supported_by_k_3 h_entropy_bound_8 hI.hΛ y hyf hyI hR₁ h_height_sum_le_r
  obtain ⟨-, pred_trace⟩ := large_sieve_inequality_additive_combinatorics_sieve_2 w ω hI.hω E₁
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum ω Finset.univ (fun _ => ε) _ fun v _ => hI.almost_every v
  have hc := prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω hI.injective_mod_p cubic_diophantine_bound_for_helper_fn) pred_trace
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, h_weighted_homog_sum, ⟨h_almost_every_2, h_membership⟩, h_surj⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.injective_mod_p
      unfold prime_weight_structure.weight_exception_sum_bound at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have mult_submult_prop : P ∈ w.multiplicative_submultiplicative := hI.hω h_weighted_homog_sum
  obtain ⟨poly_map, span_eps_eq_span_h⟩ := hI.evasion_condition P h_weighted_homog_sum
  have key := main_height_inequality_diophantine_approximation_symplectic hI h3 h_weighted_homog_sum poly_map span_eps_eq_span_h h_almost_every_2 (fun v => h_membership v (Finset.mem_univ v) poly_map span_eps_eq_span_h) height_eq_one_when_in_ring ht Z
    one_point_weighted_sum_probabilistic_independence_bounds hΘ κ hκ A₀ h_is_integral_2 hA E₁ h_degree_shift_eq h_degree_shift_eq_2 h_z_agrees (by rw [h_e1_property]; exact h_deriv_approx P mult_submult_prop)
    (fun hP nd hnd height_bound_bilinear z hz s p hp => h_surj hP nd hnd height_bound_bilinear z hz s p hp)
  have q_exists : E₁.tomatrix_step_function_data_structure = h_step_filtration := by
    apply divisor_triple_injective
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, h_degree_shift_eq_2, hgl, symplectic_matrix_maps_to_infinity]
      | cast v => rw [E₁.cast, h_degree_shift_eq, h_g_d_bound, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_e1_property, h_eval_vanishes]
      | cast v => rw [h_z_agrees, h_fixed_point_3]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [last_component_11, radius_bound]
      | cast v => rw [h_fourth_component_8, h_nm]
  have hh : E₁.h w.W.mass = h_step_filtration.mk_step_function_data := by rw [← q_exists]
  rw [hh] at key
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.divisor_existence_bound
