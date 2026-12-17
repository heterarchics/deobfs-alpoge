module
public import Proofs.house_bound_generators
public import Proofs.measurable_derivative_independence
public import Proofs.galois_approximation_props
public import Proofs.exponential_integral_bound
public import Proofs.scaling_parameter_bounds
public import Proofs.projection_module_properties
public import Proofs.field_sieve_invariants

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace large_construction_data

open Classical in
theorem existence_of_bounded_parameter_algebraic_independence_transformed_family (hC : main_approximation_property_field_galois_approximation L) :
    ∃ C_map_subtype_commutes : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ}
      [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball] (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball), C_map_subtype_commutes ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball, proper_analytic_action_data (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ C_map_subtype_commutes
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ C_map_subtype_commutes
    ∃ y_coord Y_function_t_eq_s_plus_one : w.W.M.F,
      w.IsRat y_coord R₁ (D.N * D.derivative_extension_analytic + R₁) ∧
      dist y_coord (w.multi_sieve_apply (fun i : κ × Fin D.N => D.approx_condition i.1) (fun i o => truncation_to_zmod (rho_image_in_adjoin i.1) (X i o))) ≤
        4 * w.supported_by_K_only * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.corrected_integral_def (D.ν X) y_coord ≤ D.N * (D.derivative_extension_analytic - ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
        ((D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)).power_param (D.g.β * Real.exp (D.commuting_subalgebra_def α * D.g.η)) (D.norm_estimate_quadratic_remainder α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat Y_function_t_eq_s_plus_one R₁ (D.N * D.derivation_basis_derivation_wronskian_galois_invariance + R₁) ∧
      dist Y_function_t_eq_s_plus_one (w.multi_sieve_apply (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.supported_by_K_only * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.corrected_integral_def (D.ν X) Y_function_t_eq_s_plus_one ≤ D.N * (D.derivation_basis_derivation_wronskian_galois_invariance - ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
        (((D.amf_construction α).truncated_function_extension (D.iA α)).power_param (D.g.β * Real.exp (D.iA α * D.g.η)) (D.norm_estimate_quadratic_remainder α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ rho_image_in_adjoin _ rho_image_in_ball _ D h_witness_76 hc X hX R₁ m₁
  obtain ⟨h_omega_ge_half, hn', h_log_ratio, hY', hT', hτ', h_beta_tau_ge_one, -, -, coroot_commutes_with_other_e, hG', h_decay_bound, mono_estimates⟩ := D.inner'
  have h_sc_lower_bound : (100 : ℝ) ≤ D.sc.T := D.sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ D.sc.T := by linarith only [h_sc_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < D.sc.T := by linarith only [h_sc_lower_bound]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have valuation_bound_12 : (1 : ℝ) ≤ D.sc'.T := le_trans analytic_approx_3 hTT'
  have h_prod_measure : (0 : ℝ) < D.sc'.T := by linarith only [valuation_bound_12]
  have h_beta_bound_3 : D.sc.T ^ c ≤ D.g.β := D.jacobian_u_bound_exp.1.2.2.2.1
  have one_le_exp_beta : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ analytic_approx_3) h_beta_bound_3
  have beta_ne_zero : (0 : ℝ) < D.g.β := by linarith only [one_le_exp_beta]
  have beta_in_t : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have hc1 : 1 ≤ c₁ := by omega
  have h_r_bound_le_qy : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.Y_lower_bound_seven]
  have log_height_nonneg_2 : (0 : ℝ) ≤ D.sc.Y := by linarith only [h_r_bound_le_qy]
  have h_min_spec : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.t_upper_bound, h_sc_lower_bound]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.chain_edge_lengths_positive.le (one_le_pow₀ valuation_bound_12)) coroot_commutes_with_other_e
  have h_iso : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left h_min_spec (one_le_pow₀ valuation_bound_12)) hG'
  have h_card_le_bound_3 : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have h_support_ge_100 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have eval_sum_result : w.supported_by_K_only ^ 10 ≤ D.sc.T := D.jacobian_u_bound_exp.2.2.2
    have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ (by linarith only [h_support_ge_100]) (by norm_num)
    linarith only [h_card_le_bound_3, this, eval_sum_result]
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_D_ge_one
  have independent_data_wit : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have h_last_6 : w.m0 ≠ 0 := w.entropy_admissible.h_m0_pos_2.ne'
  have v1_ge_one : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ analytic_approx_3) D.t_pow_c_le_v1
  have h_rpow_nonneg_2 : D.v₁ ≠ 0 := by
    intro h; rw [h] at v1_ge_one; norm_num at v1_ge_one
  have h_bounding_fn_eq_2 : ∀ α, rho_image_in_adjoin α = w.m0 * D.N₀ * D.u α * D.v₁ := D.bounding_formula
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (rho_image_in_adjoin α) (by rw [h_bounding_fn_eq_2 α, h]; ring)
  have h_sum_eq_zero_2 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne rho_image_in_ball (by rw [D.rho_image_in_ball_2 α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨h_last_6⟩
  haveI : NeZero D.v₁ := ⟨h_rpow_nonneg_2⟩
  haveI h_m_le_z : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero independent_data_wit (hu0 α)⟩
  haveI v_ne_zero : ∀ α, NeZero (D.v' α) := fun α => ⟨h_sum_eq_zero_2 α⟩
  have bounding_fn_eq : ∀ α, rho_image_in_adjoin α = D.Ω α * D.v₁ := fun α => by
    rw [h_bounding_fn_eq_2 α]; simp only [large_construction_data.Ω, large_construction_data.M]; ring
  have witt_map_in_graded_ideal : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero h_last_6 (mul_ne_zero independent_data_wit (hu0 α)))
  have h_height_lower_2 : ∀ α, (D.N₀ : ℝ) ≤ rho_image_in_adjoin α := fun α => by
    have : D.N₀ ≤ rho_image_in_adjoin α := by
      rw [h_bounding_fn_eq_2 α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_last_6)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h_rpow_nonneg_2)
    exact_mod_cast this
  have bound_le_rho : ∀ α, (rho_image_in_adjoin α : ℝ) ≤ rho_image_in_ball := fun α => by
    have : rho_image_in_adjoin α ≤ rho_image_in_ball := by rw [D.rho_image_in_ball_2 α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (h_sum_eq_zero_2 α))
    exact_mod_cast this
  have h_det_norm_lower_bound : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t ?_) (pow_nonneg log_height_nonneg_2 _)) D.h_approx_bound_24
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_strict_witness : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ h_r_bound_le_qy (by have := D.sc.n_at_least_one; omega)
  have h_is_closed_t : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ beta_in_t (by omega))
  have h_pow_pos_2 : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have eval_sum_result : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ beta_in_t (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      have reduction_coordinate_height_dichotomy : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, h_sc_lower_bound]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact reduction_coordinate_height_dichotomy
    linarith only [h2, h3]
  have h_remaining_20 : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have h_last_7 : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans h_det_norm_lower_bound hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left eval_sum_result (pow_nonneg log_height_nonneg_2 D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul h_beta_tau_ge_one h_last_7 (by positivity) (le_trans (by positivity) h_beta_tau_ge_one)
  have hA' : ∀ α, ∃ J' : w.field_sieve_data D.scale_params 1 (rho_image_in_adjoin α) (D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)).iterative_join, J'.Y = (D.approx_condition α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (D.approx_condition α) (sc' := D.scale_params)
      (D.ω₁'.trans (h_omega_ge_half.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.lo_eq_sc.trans (h_log_ratio.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.galois_group_eq]; exact h_iso) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := h_remaining_20 (rho_image_in_adjoin α) (h_height_lower_2 α)
        have card_times_scale_ge_one : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, card_times_scale_ge_one])
    obtain ⟨J₂, h_compat_3⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w J₁ (D.g.eq_additive_combinatorics_sieve_3 (D.tiles α).2.2).symm
    exact ⟨J₂, h_compat_3.trans hJ₁⟩
  choose h_choice_13 witness_choice using hA'
  have hB' : ∀ α, ∃ J' : w.field_sieve_data D.sc' D.σ rho_image_in_ball ((D.amf_construction α).truncated_function_extension (D.iA α)).iterative_join, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (D.JB α) (sc' := D.sc') h_omega_ge_half hn' h_log_ratio hY' hTT' hee h_iso hτ'
      (by rw [hY', hn']; exact h_remaining_20 rho_image_in_ball (le_trans (h_height_lower_2 α) (bound_le_rho α)))
    obtain ⟨J₂, h_compat_3⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w J₁
      ((D.amf_construction α).t_eq_t (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, h_compat_3.trans hJ₁⟩
  choose h_choice_witness hsb_witness using hB'
  have h_approximation_prop_2 : w.full_approximation_property_field_sieve_construction c0 D.scale_params D.g :=
    main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.property_invariant_under_params w mono_estimates D.ω₁' D.T₁' D.e₁' D.τ₁' D.lo_eq_sc D.Y₁')
  have full_approx_prop : w.full_approximation_property_field_sieve_construction c0 D.sc' D.g := main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) mono_estimates
  have h_smul_collinear : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.h_one_le_r (by omega)
      _ ≤ D.g.β := D.h_rc_le_beta
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right beta_ne_zero.le valuation_bound_12
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta valuation_bound_12) (by omega)
      _ ≤ D.sc'.G := h_decay_bound
  have hz_in_prime_comp : D.z ≤ D.sc'.T := le_trans D.norm_bounds_under_homomorphism hTT'
  have h_module_conversion : (1 : ℝ) ≤ rho_image_in_ball := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne rho_image_in_ball)
  have norm_nonneg_z : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_module_conversion)) D.card_log_bound
  have h_antidiag_card_bound : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have omega_bound : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ rho_image_in_adjoin α := fun α => by
    rw [bounding_fn_eq α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans h_pow_pos_2 D.t_pow_c_le_v1) (Nat.cast_nonneg _)
  have omega_bound_3 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ rho_image_in_ball := fun α => le_trans (omega_bound α) (bound_le_rho α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.card_D_pos.ne') (le_trans (D.frobenius_condition p hp).2.2.1 hTT')
    · exact le_trans ((D.h_good_bounds _ ((mem_primes_in_set_finset_iff D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.exists_small_generators hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.place_ideal p ≠ ⊥ ∧ D.place_ideal p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.place_ideal p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ valuation_bound_12 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h_witness_2 : ∀ α p, D.norm_estimate_quadratic_remainder α p = 0 ∨ D.g.β / D.sc'.T ≤ D.norm_estimate_quadratic_remainder α p ∧ D.norm_estimate_quadratic_remainder α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have eval_homogeneous_division_equivalence : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left beta_ne_zero.le valuation_subring_integral hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' beta_ne_zero.le
    unfold large_construction_data.norm_estimate_quadratic_remainder
    split_ifs
    · rcases D.s_bounded α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans eval_homogeneous_division_equivalence h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans eval_homogeneous_division_equivalence D.beta_ratio_le, le_trans D.a2_le_gbeta_t hmul⟩
    · exact Or.inl rfl
  have h_weight_le_place : ∀ α p, D.norm_estimate_quadratic_remainder α p ≤ D.place_weight_algebraic_independence_transformed_family p := by
    intro α p
    unfold large_construction_data.norm_estimate_quadratic_remainder large_construction_data.place_weight_algebraic_independence_transformed_family
    split_ifs
    · exact D.infl_s_le_iterate α p
    · exact le_rfl
    · exact le_rfl
  have place_weight_nonneg : ∀ p, 0 ≤ D.place_weight_algebraic_independence_transformed_family p := by
    intro p
    unfold large_construction_data.place_weight_algebraic_independence_transformed_family
    split_ifs
    · exact D.galois_approx_nonneg p
    · exact le_trans (div_nonneg beta_ne_zero.le valuation_subring_integral.le) D.beta_ratio_le
    · exact le_rfl
  have h_meet_step : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ valuation_bound_12 (by omega)) D.dimension_at_least_eight
  have h_norm_not_dvd : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ analytic_approx_3
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ analytic_approx_3 hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, h_sc_lower_bound]
    linarith only [D.cell_dimension_bound, h1, h_beta_bound_3]
  have theta_pow_pos : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.card_log_bound
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h_sum_eq_zero_2 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ rho_image_in_ball :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (rho_image_in_adjoin α))) (D.rho_image_in_ball_2 α).symm.le
    exact_mod_cast this
  have h_theta_rename : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [norm_nonneg_z]
  have height_log_bound_2 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (rho_image_in_adjoin α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (rho_image_in_adjoin α)) (bound_le_rho α))
      (Nat.cast_nonneg _)) D.card_log_bound
  have log_b_nonneg : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball ≤ D.z := fun _ => D.card_log_bound
  have h_height_lower_bound_3 : ∀ α, D.scale_params.Y ^ D.scale_params.n * (D.g.β * D.scale_params.T) ^ c0 ≤ rho_image_in_adjoin α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul h_strict_witness h_is_closed_t (by positivity) (pow_nonneg log_height_nonneg_2 _)) (le_trans h_det_norm_lower_bound (h_height_lower_2 α))
  have h_scale_bound_4 : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ rho_image_in_ball := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left h_is_closed_t (pow_nonneg log_height_nonneg_2 _))
      (le_trans h_det_norm_lower_bound (le_trans (h_height_lower_2 α) (bound_le_rho α)))
  have hfA : ∀ α i, (D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)).f i ≤ D.scale_params.n := by
    intro α i; rw [D.n₁']; simp only [Parameters.interval_indicator_function]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.amf_construction α).truncated_function_extension (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [flat_sequence.truncated_function_extension, flat_sequence.min_remainder]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.amf_construction α).anti (Nat.zero_le i)) (D.construction_degree_le α))
    · exact Nat.zero_le _
  have h_equiv_structure : ∀ α, (D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)).morphism_structure (D.g.β * Real.exp (D.commuting_subalgebra_def α * D.g.η)) := by
    intro α i _ _ hf
    simp only [Parameters.interval_indicator_function] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.commuting_subalgebra_def α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.h_eta_pos_3.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) beta_ne_zero.le
    · exact absurd rfl hf
  have h_equiv_structure_2 : ∀ α, ((D.amf_construction α).truncated_function_extension (D.iA α)).morphism_structure (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [flat_sequence.truncated_function_extension] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.h_eta_pos_3.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) beta_ne_zero.le
    · exact absurd rfl hf
  have h_val_bound_9 : proper_analytic_action_data fun o (k : κ × Fin D.N) =>
      ((fun k o => truncation_to_zmod (rho_image_in_adjoin k.1) (X k o)) k o, (fun k o => quotient_mod_v (rho_image_in_adjoin k.1) (D.v' k.1) (X k o)) k o) :=
    indexed_pair_decomposition_measurable (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (rho_image_in_adjoin := fun k : κ × Fin D.N => rho_image_in_adjoin k.1)
      (fun k => by rw [h_bounding_fn_eq_2 k.1]; simp only [large_construction_data.M]; ring) (fun k => D.rho_image_in_ball_2 k.1) hX
  have h_dep_2 : proper_analytic_action_data fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : saturation_set) => ()) k o) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (uniform_ball w.D rho_image_in_ball)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := support_of_finite_product_eq _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun k : κ × Fin D.N =>
      (D.norm_estimate_quadratic_remainder k.1 p).toNNReal • gamma_condition w.W (fun o => (Ideal.Quotient.mk (D.place_ideal p)
        (w.twisted_module_map 1 (fun o => truncation_to_zmod (rho_image_in_adjoin k.1) (X k o)) o), quotient_by_omega (D.Ω k.1) (truncation_to_zmod (rho_image_in_adjoin k.1) (X k o)),
          quotient_mod_v (rho_image_in_adjoin k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [large_construction_data.ν, mk_finite_support_n_at_prime _ hp]
    exact congrArg _ (D.product_equals_local_invariant hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun k : κ × Fin D.N =>
      (D.norm_estimate_quadratic_remainder k.1 p).toNNReal • gamma_condition w.W (fun o => (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map D.σ (X k) o),
        quotient_by_omega (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [large_construction_data.ν, mk_finite_support_n_at_prime _ hp]
    exact congrArg _ (D.product_equals_local_invariant_variant hX hp).symm
  obtain ⟨y_coord, h_coord_3, h_coord, h_y_coord⟩ := hS w D.scale_params D.g h_approximation_prop_2 1 κ (by rw [D.T₁']; exact h_antidiag_card_bound)
    (fun α => D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)) hfA (fun α => D.g.β * Real.exp (D.commuting_subalgebra_def α * D.g.η)) h_equiv_structure
    rho_image_in_adjoin D.z h_height_lower_bound_3 height_log_bound_2 (by rw [D.T₁']; exact hz_in_prime_comp) h_choice_13 D.R D.derivative_extension_analytic D.ε (multi_sieve_quality.Y_invariant w witness_choice D.multi_sieve_quality_2)
    D.h_one_le_r (by rw [D.galois_group_eq]; exact h_smul_collinear) (by rw [D.galois_group_eq]; exact le_trans D.derivative_bound_2 h_iso) D.epsilon_nonneg D.epsilon_at_most_one_over_hundred
    D.Ω witt_map_in_graded_ideal (by rw [D.T₁']; exact omega_bound) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.place_ideal
    (by rw [D.T₁']; exact hπ') D.norm_estimate_quadratic_remainder D.place_weight_algebraic_independence_transformed_family (by rw [D.T₁']; exact h_witness_2) h_weight_le_place place_weight_nonneg D.N
    (by rw [D.T₁']; exact h_meet_step) h_norm_not_dvd (fun α => w.D → ZMod (D.v' α)) theta_pow_pos
    (fun k o => truncation_to_zmod (rho_image_in_adjoin k.1) (X k o)) (fun k o => quotient_mod_v (rho_image_in_adjoin k.1) (D.v' k.1) (X k o)) h_val_bound_9 (D.ν X) hsupp hnA
  obtain ⟨Y_function_t_eq_s_plus_one, h_y_function_bound, h_t_eq_s_plus_one, h_last_component_35⟩ := hS w D.sc' D.g full_approx_prop D.σ κ h_antidiag_card_bound
    (fun α => (D.amf_construction α).truncated_function_extension (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) h_equiv_structure_2
    (fun _ => rho_image_in_ball) D.z h_scale_bound_4 log_b_nonneg hz_in_prime_comp h_choice_witness D.R D.derivation_basis_derivation_wronskian_galois_invariance D.ε (multi_sieve_quality.Y_invariant w hsb_witness D.sieve_quality)
    D.h_one_le_r h_smul_collinear (le_trans D.wronskian_bound h_iso) D.epsilon_nonneg D.epsilon_at_most_one_over_hundred
    D.Ω witt_map_in_graded_ideal omega_bound_3 (D.Ps ∪ D.P₂) hPs π D.place_ideal hπ' D.norm_estimate_quadratic_remainder D.place_weight_algebraic_independence_transformed_family h_witness_2 h_weight_le_place place_weight_nonneg D.N h_meet_step h_norm_not_dvd
    (fun _ => Unit) h_theta_rename X (fun _ _ => ()) h_dep_2 (D.ν X) hsupp hnB
  have h_prod_lower_bound : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.ratio_pos_x
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.h_one_le_r) valuation_bound_12
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ h_prod_lower_bound (Nat.le_succ _)
  have h_log_nonneg_14 : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have h_scale_lower : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans h_sc_lower_bound hTT') D.sc'.t_upper_bound
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, h_scale_lower, one_le_exp_beta]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_prod_lower_bound h_log_nonneg_14) (Nat.le_succ _)
  have approx_comb_bound_2 : w.multi_sieve_apply (fun k : κ × Fin D.N => h_choice_13 k.1) (fun k o => truncation_to_zmod (rho_image_in_adjoin k.1) (X k o)) =
      w.multi_sieve_apply (fun i : κ × Fin D.N => D.approx_condition i.1) (fun i o => truncation_to_zmod (rho_image_in_adjoin i.1) (X i o)) := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, witness_choice]
  have h_sieve_apply_eq : w.multi_sieve_apply (fun k : κ × Fin D.N => h_choice_witness k.1) X = w.multi_sieve_apply (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, hsb_witness]
  rw [D.T₁'] at h_coord_3 h_coord h_y_coord
  rw [D.galois_group_eq] at h_y_coord
  rw [approx_comb_bound_2] at h_coord
  rw [h_sieve_apply_eq] at h_t_eq_s_plus_one
  exact ⟨y_coord, Y_function_t_eq_s_plus_one, Ext.IsRat.mono h_coord_3 hR₁ (add_le_add le_rfl hR₁), h_coord, le_trans h_y_coord (add_le_add le_rfl hm₁),
    Ext.IsRat.mono h_y_function_bound hR₁ (add_le_add le_rfl hR₁), h_t_eq_s_plus_one, le_trans h_last_component_35 (add_le_add le_rfl hm₁)⟩

theorem exponential_difference_bound {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ}
    [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball] (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball) {p : transcendental_witness L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.commuting_subalgebra_def α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)).power_param (D.g.β * Real.exp (D.commuting_subalgebra_def α * D.g.η)) (D.norm_estimate_quadratic_remainder α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.amf_construction α).truncated_function_extension (D.iA α)).power_param (D.g.β * Real.exp (D.iA α * D.g.η)) (D.norm_estimate_quadratic_remainder α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.ps_disjoint_p2 h hp
  have h_witness_2 : D.norm_estimate_quadratic_remainder α p = D.a₂ := by simp only [norm_estimate_quadratic_remainder, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (mem_primes_in_set_finset_iff D.Qs p).1 hp
  have valuation_subring_integral : (0 : ℝ) < D.sc.T := by linarith only [D.sc.sc_T_lower_bound]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.beta_pos_x.le valuation_subring_integral.le) D.beta_ratio_le
  rw [h_witness_2]
  refine ⟨(integral_bounds_field_galois_approximation D.g (D.tiles α).2.2 ((D.h_good_bounds _ hQ).2.2.2 α) (D.exp_upper_bound_2 α)).1, ?_⟩
  unfold CoefficientData.power_param
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.h_eta_pos_3.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.beta_pos_x.le (Real.exp_pos _).le)) ha)

end large_construction_data
end additive_combinatorics_sieve.Field.field_galois_approximation
