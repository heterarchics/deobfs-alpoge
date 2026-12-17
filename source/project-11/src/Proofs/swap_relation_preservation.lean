import Proofs.bilinear_form_bounds
import Proofs.coefficient_update_bounds
import Proofs.diophantine_approximation_step
import Proofs.diophantine_approx_lattice
import Proofs.modular_lattice_metric
import Proofs.permutation_action_renaming

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem swap_identity {σ : Type} [DecidableEq σ] (Z : σ → integer_field_index) (α γ : σ) :
    linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 0 = Z := by
  simp [linear_combination_update_multivariate_polynomial_homogeneous]

private theorem swap_preserves_relation_diophantine_approximation_construction {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → integer_field_index} {p : ℝ}
    (morphism_evaluation_at_points : disagreement_probability_le Z Z' p) (α γ : σ) (b c : ℤ) : disagreement_probability_le (linear_combination_update_multivariate_polynomial_homogeneous Z α γ b c) (linear_combination_update_multivariate_polynomial_homogeneous Z' α
                                   γ b c) p := by
  have := Fintype.ofFinite σ
  convert approx_congruence_composition_proof Z Z' p morphism_evaluation_at_points (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [linear_combination_update_multivariate_polynomial_homogeneous, hx]

private theorem inverse_action_left_cancel_diophantine_approximation_construction {σ : Type} (g : exists_renaming_subgroup) (Z : σ → integer_field_index) : apply_function_to_family g⁻¹ (apply_function_to_family g
    Z) = Z :=
  funext fun α => probabilistic_independence_bounds.kernel_distance_bounds.action_inv_cancel g (Z α)

private theorem unique_vertex_for_degree_one {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : partition_block dep, G.partition_block.fst_2 β₀ = l ∧ G.partition_block.snd_2 β₀ = 0 ∧ ∀ β : partition_block dep, G.partition_block.fst_2 β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem swap_update_coefficient {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : is_norm_on_R2 dep → integer_field_index)
    (z : ι → ℤ) (l : ι) (β₀ : partition_block dep) (hl : G.partition_block.fst_2 β₀ = l)
    (huniq : ∀ β : partition_block dep, G.partition_block.fst_2 β = l → β = β₀) :
    linear_combination_update_multivariate_polynomial_homogeneous (G.step_update dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.step_update dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [linear_combination_update_multivariate_polynomial_homogeneous, G.step_update]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [linear_combination_update_multivariate_polynomial_homogeneous, G.step_update, hl]
    · have h_beta_ne_l : G.partition_block.fst_2 β ≠ l := fun h => hβ (huniq β h)
      simp [linear_combination_update_multivariate_polynomial_homogeneous, G.step_update, hβ, h_beta_ne_l]

namespace construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : construction_data_diophantine_approximation_construction K dep τ}
  (V : a.representation_data_step_approximation_galois)

theorem sum_term_upper_bound (h : K.all_hypotheses_bundle_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : partition_block dep → ℝ≥0) (hz : a.valid_params_structure z) (hl : dep l = 1) (h_eval_vanishes : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (h_last_hyp : g ≤ K.Q)
    (group_action_jet_smoothness : ∀ β, s β = if G.partition_block.fst_2 β = l then 1 else 0) :
    gaussian_prime_sum_bounds.truncated_log_sum A u (g * K.sqrt_kappa_prime) (V.sub_from ⟨z, s, 0, b⟩) (V.sub_from ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.decaying_lambda 2 * K.J := by
  have hN := h.from_parameter_inequality_bounds_2
  obtain ⟨β₀, h_beta_zero, h_unique_basis, basis_element_unique⟩ := unique_vertex_for_degree_one hl
  have support_subset_s : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [group_action_jet_smoothness, h_beta_zero]
    · have h_beta_ne_l : G.partition_block.fst_2 β ≠ l := fun h' => hβ (basis_element_unique β h')
      simp [group_action_jet_smoothness, hβ, h_beta_ne_l]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : partition_block dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [support_subset_s]; split_ifs <;> simp, by simp⟩
  have hw : nontrivial_scaling s 0 := ⟨hst, β₀, Or.inl (by simp [support_subset_s])⟩
  obtain ⟨y_exists, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : interleave_condition (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert consecutive_values_ordered hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, indicator_nnr, h_unique_basis, support_subset_s]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (level_count_and_weight_sum_bound hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.Q_pow_monotone (by norm_num)
    nlinarith [hN.Q_lower_bound_100]
  have h_trans_basis := probabilistic_invariance_under_group_action_main a.frame a.tower_bound_b 0 a.indexed_family_indep (a.move z)
  have h_separation_2 : K.separation_hypothesis (apply_function_to_family (a.move z) a.frame) a.tower_bound_b (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { indexed_family_indep := h_trans_basis
      lam_ge_100 := fun δ => (a.size δ).2
      card := (card_bound_Q15 hN hs).2.2
      ne := by simp
      distance_p1X_2L := a.distance_p1X_2L β₀
      card_is_finite := y_exists.smul hN _ (V.finite_step_range s 0)
      rep := hrep.smul hN _ a.indexed_family_indep.1
      false_true_indicator_interleave := zero_set_degree_bound_degree_bounds_and_linear_dependence
      sum_le := hsum }
  obtain ⟨f, last_component_2, hcon⟩ := h.property_parameter_inequality_bounds_2 _ _ _ _ _ _ h_separation_2
  have z_exp_bound : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.index_to_nat l = Real.exp (a.index_to_nat l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.h_tau_k_bound l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.j_positive.le (hN.Q_pow_ge_one 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.index_to_nat l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.index_to_nat l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg h_eval_vanishes.le⟩
  have h_s_zero_pos : 0 < s₀ := by omega
  have u_dvd_s0 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have h_s0_exp_bound : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have log_u_bound_2 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd h_s_zero_pos u_dvd_s0
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos u_dvd_s0 h_s_zero_pos)]
    linarith
  have h_k_pos : 0 < K.k := by have := hN.nodes.1; omega
  have h_k_le_d : (0 : ℝ) < K.k := by exact_mod_cast h_k_pos
  obtain ⟨hC₁, hC₂, c_pos, -⟩ := hN.ceil_4_bounds_constant_q_pow_bounds
  have hφ : 0 ≤ g * K.sqrt_kappa_prime := mul_nonneg hg hN.sqrt_kappa_prime_positive.le
  have h_scaled_ge_one : 1 ≤ K.decaying_lambda 4 := hN.ge_one_bounded (by norm_num)
  have lambda_bound_3 : (K.k : ℝ) * (2 * K.decaying_lambda 60) ≤ K.k * K.decaying_lambda 52 := by
    have := hN.gap_exceeds_100 (i := 52) (j := 60) (by norm_num)
    have := hN.pos_constant_q_pow_bounds_2 60
    gcongr
    linarith
  have h_scaled_lambda_le : (K.k : ℝ) * (2 * K.decaying_lambda 60) ≤ K.k * K.decaying_lambda 50 :=
    lambda_bound_3.trans (by gcongr; exact hN.antitone_constant_q_pow_bounds (by norm_num))
  have aeval_ne_zero_3 : 2 ≤ K.Q ^ 10 := by
    have := hN.Q_pow_gap_exceeds_100_nat (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have h_degree_bound_25 : 100 ≤ K.Q ^ 9 := by
    have := hN.Q_pow_gap_exceeds_100_nat (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, supported_by_k⟩ := hcon s₀ u ⌈g * K.sqrt_kappa_prime⌉₊ (K.k * ⌈K.decaying_lambda 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.decaying_lambda 4⌉₊ : ℕ)) h_s_zero_pos u_dvd_s0 (Nat.mul_pos h_k_pos c_pos)
  have k_times_diff_lt_c : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.decaying_lambda 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.decaying_lambda 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have c_le_k_times_v : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have level_minus_ceil_le_c_over_k : (V.level s 0 b : ℝ) - ⌈K.decaying_lambda 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ h_k_le_d]
    linarith
  have level_lower_bound : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ h_k_le_d]
    linarith
  have hw₁ := V.sqrt_kappa_level_bound s 0 b
  have hw₂ := V.sqrt_kappa_level_bound s 0 (b - g)
  have hG₁ : g * K.sqrt_kappa_prime ≤ ⌈g * K.sqrt_kappa_prime⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.sqrt_kappa_prime⌉₊ : ℝ) < g * K.sqrt_kappa_prime + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.decaying_lambda 4 := by
    rw [abs_le]
    constructor <;> linarith
  have cast_sub_mul_eq : ((c - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.decaying_lambda 4 := by
    rw [cast_sub_mul_eq, sub_div, mul_div_cancel_right₀ _ h_k_le_d.ne', abs_le]
    constructor <;> linarith
  have hf₀ := last_component_2 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, swap_identity] at hf₀
  have h_lie_algebra : K.representative_condition (G.step_update dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.decaying_lambda 52) 90 2 :=
    (hf₀.decrease_index_under_perturbation (i := 97) hN (a.move_image_compatibility z hz)).mono hN lambda_bound_3 (by norm_num) le_rfl
  have h_rk_apply := hf₀.smul hN (a.move z)⁻¹ h_trans_basis.1
  rw [inverse_action_left_cancel_diophantine_approximation_construction] at h_rk_apply
  have hHL := a.diophantine_approximation_bound_step_approximation_galois hN hs K.k s 0 _ h_k_pos hst (h_rk_apply.mono hN h_scaled_lambda_le (by norm_num) aeval_ne_zero_3)
  rw [parameter_data_structure.degree_invariant_under_group_action _ hf₀.1.1] at hHL
  rw [parameter_data_structure.degree_invariant_under_group_action _ (V.finite_step_range s 0)] at supported_by_k
  have bilinear_form_sub_left := (last_component_2 s₀ h_s0_exp_bound).decrease_index_under_perturbation (i := 97) hN (swap_preserves_relation_diophantine_approximation_construction (a.move_image_compatibility z hz) _ _ 1 _)
  rw [hs₀, swap_update_coefficient a.frame z l β₀ h_beta_zero basis_element_unique] at bilinear_form_sub_left
  have h_nilpotent_2 : ∀ β, s β ≤ (0 : partition_block dep → ℝ≥0) β ∨ Function.update z l 0 (G.partition_block.fst_2 β) = 0 := by
    intro β
    by_cases hβ : G.partition_block.fst_2 β = l
    · right
      simp [hβ]
    · left
      simp [group_action_jet_smoothness, hβ]
  have rank_bound_2 : K.representative_condition (G.step_update dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.decaying_lambda 52) 90 2 := by
    rw [parameter_data_structure.shift_preserves_predicate a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [parameter_data_structure.shift_preserves_predicate a.frame (Function.update z l 0) s 0 _ _ _ _ _ h_nilpotent_2] at bilinear_form_sub_left
    exact bilinear_form_sub_left.mono hN lambda_bound_3 (by norm_num) le_rfl
  have ts₁ := a.major_step_approximation hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.decaying_lambda 4) h_k_pos hw
    h_lie_algebra hd₁
  have ts₂ := a.major_step_approximation hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.decaying_lambda 4) h_k_pos hw rank_bound_2 hd₂
  rw [cast_sub_mul_eq] at ts₂
  have h_good_seq_props : a.valid_params_structure 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_witness_27 := (representation_evaluation_approximation hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have coeff_eq_2 := (representation_evaluation_approximation hN hs V ⟨0, s, 0, b - g⟩ ⟨h_good_seq_props, hw⟩).1
  have dA := h_witness_27.distance_triangle_inequality_step_approximation_galois hN hs ts₁ (by omega)
  have d_a_param := ts₂.distance_triangle_inequality_step_approximation_galois hN hs coeff_eq_2 (by omega)
  have hmid : gaussian_prime_sum_bounds.truncated_log_sum A u ⌈g * K.sqrt_kappa_prime⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k)) ≤ 5 * K.decaying_lambda 5 * K.J := by
    have hX := (gaussian_prime_sum_bounds.truncated_sum_bound_main A u (⌈g * K.sqrt_kappa_prime⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have from_membership : (1 : ℝ) ≤ K.k * K.decaying_lambda 9 * K.lam_constant :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast h_k_pos)
        (hN.ge_one_bounded (by norm_num))) hN.lam_constant_at_least_one
    have left_kernel_of_one_minus_eps := le_mul_of_one_le_left hN.j_positive.le from_membership
    have h_div_le_self : (K.k : ℝ) * (K.decaying_lambda 60 * K.lam_constant * K.J) ≤
        K.k * (K.decaying_lambda 9 * K.lam_constant * K.J) := by
      have := hN.antitone_constant_q_pow_bounds (i := 9) (j := 60) (by norm_num)
      have := hN.lam_constant_positive
      have := hN.j_positive
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ h_k_le_d.le) hX
    have hB := mul_le_mul_of_nonneg_left hD h_k_le_d.le
    have e : (K.k : ℝ) * K.decaying_lambda 4 * (5 * K.decaying_lambda 5 * K.J) =
        5 * (K.k * K.decaying_lambda 9 * K.lam_constant * K.J) := by
      linear_combination (5 * K.k * K.J) * K.sequence_multiplicative_property 4 5
    push_cast at supported_by_k
    refine le_of_mul_le_mul_left ?_ (mul_pos h_k_le_d (hN.pos_constant_q_pow_bounds_2 4))
    linarith
  have hmono := (bilinear_lipschitz_energy.main_result_pairwise_coprime_sum_bound A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.sqrt_kappa_prime ≤ K.lam_constant := by
    linarith [hN.bounded_by_constant_q_pow_bounds.2, hN.lam_constant_positive]
  have phi_property : g * K.sqrt_kappa_prime ≤ K.Q * K.lam_constant :=
    mul_le_mul h_last_hyp hσ hN.sqrt_kappa_prime_positive.le hN.Q_pos.le
  have div_pow_anti_le := hN.div_Q_pow_anti_le zero_le_one (i := 4) (j := 32) (by norm_num)
  have h_pow_anti_le := hN.div_Q_pow_anti_le zero_le_one (i := 4) (j := 60) (by norm_num)
  have h_last_bound := hN.lam_constant_positive.ne'
  have hq4 := (hN.Q_pow_positive 4).ne'
  have hr₁ : 2 * (2 * K.decaying_lambda 4) / K.lam_constant = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [parameter_data_structure.sequence_formula]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.decaying_lambda 4) / K.lam_constant = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [parameter_data_structure.sequence_formula]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at d_a_param
  have normalized_log_height := valued_lattice.rel_nonneg_modular_lattice_metric_2 ((f 0).step c) (V.sub_from ⟨z, s, 0, b⟩)
  have modular_metric_nonneg := valued_lattice.rel_nonneg_modular_lattice_metric_2 (V.sub_from ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k))
  rw [valued_lattice.symmetric_rel_decomposition] at dA d_a_param
  have hrel : valued_lattice.rel (V.sub_from ⟨z, s, 0, b⟩) ((f 0).step c) +
      valued_lattice.rel ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k))
        (V.sub_from ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.Q_pow_positive 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have h_log_bound_7 : Real.log u * (g * K.sqrt_kappa_prime) * (valued_lattice.rel (V.sub_from ⟨z, s, 0, b⟩)
      ((f 0).step c) + valued_lattice.rel ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k))
        (V.sub_from ⟨0, s, 0, b - g⟩)) ≤ 90 * K.decaying_lambda 3 * K.J := by
    have left_kernel_of_one_minus_eps := hN.j_positive
    have h₁ : Real.log u * (g * K.sqrt_kappa_prime) ≤ 3 * K.J * (K.Q * K.lam_constant) :=
      mul_le_mul log_u_bound_2 phi_property hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _) (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _))
      (by have := hN.Q_pos; have := hN.lam_constant_positive; positivity)
    have e : 3 * K.J * (K.Q * K.lam_constant) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.decaying_lambda 3 * K.J := by
      have := hN.Q_pos.ne'
      rw [parameter_data_structure.sequence_formula]
      field_simp
      ring
    linarith
  have hfin : 90 * K.decaying_lambda 3 * K.J + 5 * K.decaying_lambda 5 * K.J ≤ 3 * K.decaying_lambda 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.gap_exceeds_100 (i := 2) (j := 3) (by norm_num)) hN.j_positive.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.gap_exceeds_100 (i := 2) (j := 5) (by norm_num)) hN.j_positive.le
    have h₃ := mul_pos (hN.pos_constant_q_pow_bounds_2 2) hN.j_positive
    linarith
  have t₁ := gaussian_prime_sum_bounds.truncated_sum_subadditivity_main A u _ (V.sub_from ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.sub_from ⟨0, s, 0, b - g⟩) hφ
  have t₂ := gaussian_prime_sum_bounds.truncated_sum_subadditivity_main A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ * K.k)) (V.sub_from ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (gaussian_prime_sum_bounds.truncated_sum_bound_main A u _ (V.sub_from ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (gaussian_prime_sum_bounds.truncated_sum_bound_main A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.sqrt_kappa_prime⌉₊ *
      K.k))
    (V.sub_from ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end construction_data_diophantine_approximation_construction.representation_data_step_approximation_galois

end multivariate_polynomial_homogeneous.scale_params
