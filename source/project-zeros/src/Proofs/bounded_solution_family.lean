module
public import Proofs.main_construction_data
public import Proofs.galois_field_decomposition
public import Proofs.injective_avoiding_finite_set
public import Proofs.galois_approximation_bound_2
public import Proofs.lattice_point_height
public import Proofs.close_point_existence
public import Proofs.field_sieve_approximation_3
public import Proofs.approximation_construction_bounds_2
public import Proofs.quad_form_bounds
public import Proofs.vojta_tower_bounds_2
public import Proofs.power_sum_error_bounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_bounded_solution_family (hH : uniform_nonempty_property L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (N : ℕ) [NeZero N] (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (main_construction_data_field_galois_approximation theta_automorphic_forms F) := by
  classical
  obtain ⟨c', b_comp_c_le_one, hL⟩ := galois_approximation_existence hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g sieve_card_bound σ₀ σ₁ _ _ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ reindexed_Q _ theta_automorphic_forms F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := sieve_card_bound.2.2.1.omega_is_valid
  have supported_by_k_3 : w.supported_by_K_only ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans sieve_card_bound.2.2.2
  obtain ⟨k, k_def⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos valuation_subring_integral 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ analytic_approx
    rw [k_def]; linarith only [h1, h2, h3]
  obtain ⟨cN, c_injective, hcb⟩ := injective_avoiding_finite_set k F hF
  have mono_estimates : w.full_approximation_property_field_sieve_construction c' sc g := main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) sieve_card_bound
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans sieve_card_bound.1.2.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have log_height_nonneg : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := prime_weight_structure.weight_sum_equals_one sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.scaled_component_has P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let struct_data : structured_data w sc g c' σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q :=
    { theta_automorphic_forms with
      h_galois_bound_3 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t (by omega))
          (by positivity)) (theta_automorphic_forms.h_galois_bound_3 γ).1, (theta_automorphic_forms.h_galois_bound_3 γ).2⟩
      h_galois_bound_4 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (Nat.cast_nonneg _))
          theta_automorphic_forms.h_galois_bound_4.1, theta_automorphic_forms.h_galois_bound_4.2⟩ }
  have almost_every := fun v : Fin k => hL w sc g mono_estimates hω supported_by_k_3 σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q struct_data k h_ceil_t_pow_bound (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z h_approx_15 hzint h_fixed_point_3 h_z_prop_2 using almost_every
  let D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k :=
    { g := fun v => toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
      reduced_matrix_construction := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply c_injective
        simp [upper_unipotent_matrix_field_valuation_galois] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => theta_automorphic_forms.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = theta_automorphic_forms.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := approximation_construction_bounds.main_construction_existence_approximation_construction_bounds b_comp_c_le_one le_rfl sieve_card_bound theta_automorphic_forms k_def cN c_injective
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR h_approx_15 h_fixed_point_3 h_z_prop_2
  obtain ⟨hnz, bounded_integer_matrix_span, main_theorem_assembly_3, hfl, hsq, h_sum_bound_3⟩ := approximation_construction_bounds.cone_distance_bound_cone_evaluation_decomposition_2 b_comp_c_le_one le_rfl sieve_card_bound theta_automorphic_forms k_def hI
  have hneg := approximation_construction_bounds.lower_bound_sum_over_vectors b_comp_c_le_one le_rfl sieve_card_bound theta_automorphic_forms k_def hI
  have h_sieve_weight_2 := approximation_construction_bounds.upper_bound_coefficient_q b_comp_c_le_one le_rfl sieve_card_bound theta_automorphic_forms k_def hI
  have hfp := approximation_construction_bounds.approximation_bound_nonzero_shift b_comp_c_le_one le_rfl sieve_card_bound theta_automorphic_forms k_def hI
  have hfi := approximation_construction_bounds.approximation_bound_zero_shift b_comp_c_le_one le_rfl sieve_card_bound theta_automorphic_forms k_def hI
  have he0 := sc.chain_edge_lengths_positive
  have h_one_le_t_pow : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ analytic_approx
  have h_sc_e_bound : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    sieve_card_bound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have he1 : sc.e ≤ 1 := h_sc_e_bound.trans (inv_le_one_of_one_le₀ h_one_le_t_pow)
  have obtain_result_2 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.tau_le_bound_2.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.tau_positive_2]
  have h_inv_pow_bound : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := k_def
    cN := cN
    cn_injective := c_injective
    h_cn_range := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    cn_not_in_f := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    sc9_nonneg := by positivity
    bound_N_times_T_inv := le_rfl
    h_norm_bound_14 := hnz
    norm_identity_split_real_complex := bounded_integer_matrix_span
    error_bound_ratio := main_theorem_assembly_3
    orbit_stabilizer_counting := hfl
    sqrt_bound_6 := hsq
    neg := hneg
    house_log_bound := by
      intro u hu hu_basis t height_eq_one_when_in_ring ht Θ _ _ hΘ Z one_point_weighted_sum_probabilistic_independence_bounds κ hκ A₀ h_is_integral_2 hA
      obtain ⟨y, hy1, hy2, h_recursion_snd⟩ := existence_of_lattice_point_with_height_bound hI h3 u hu hu_basis height_eq_one_when_in_ring ht Z one_point_weighted_sum_probabilistic_independence_bounds hΘ κ (hκ.trans h_inv_pow_bound) A₀ h_is_integral_2
        (fun γ hγ o o' h => congrArg (lift_vec_to_O (w.basis_poly_term 1)) (hA γ hγ o o' h))
      have hG : theta_automorphic_forms.step_infimum_submodule t A₀ = weighted_sum_with_integral sc.n theta_automorphic_forms.b theta_automorphic_forms.j theta_automorphic_forms.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show field_degree_bound_field_galois_approximation sc g = ceiling_w_squared_T_squared (g.β * sc.T ^ 2) sc.T from rfl]; linarith [h_sum_bound_3]⟩
    h_approximation_bound_3 := by
      intro t height_eq_one_when_in_ring ht Θ _ _ hΘ Z one_point_weighted_sum_probabilistic_independence_bounds κ hκ A₀ h_is_integral_2 hA
      obtain ⟨y, hy1, hy2, h_recursion_snd⟩ := existence_of_close_point_with_bound hI h3 height_eq_one_when_in_ring ht Z one_point_weighted_sum_probabilistic_independence_bounds hΘ κ (hκ.trans h_inv_pow_bound) A₀ h_is_integral_2
        (fun γ hγ o o' h => congrArg (lift_vec_to_O (w.basis_poly_term 1)) (hA γ hγ o o' h))
      have hG : theta_automorphic_forms.step_infimum_submodule t A₀ = weighted_sum_with_integral sc.n theta_automorphic_forms.b theta_automorphic_forms.j theta_automorphic_forms.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show field_degree_bound_field_galois_approximation sc g = ceiling_w_squared_T_squared (g.β * sc.T ^ 2) sc.T from rfl]; linarith [h_sum_bound_3]⟩
    h_house_bound_8 := hfp
    galois_approx_bound_4 := hfi
    mean := h_sieve_weight_2 }⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
