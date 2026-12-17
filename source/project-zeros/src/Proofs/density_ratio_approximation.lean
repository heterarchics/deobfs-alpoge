module

public import Proofs.spectral_approximation_main
public import Proofs.crt_lift_entropy_bounds
public import Proofs.modular_reduction_crt
public import Proofs.sum_distance_bounds_2
public import Proofs.crt_independence_lift
public import Proofs.outer_measure_properties
public import Proofs.independent_family_props
public import Proofs.field_encoding_injectivity
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.density_ratio_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field modular_reduction_crt_lift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem cardinality_and_parameter_bounds (E : main_structure_spectral_character_approximation L) (hcR : 2 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hW := E.beta_T_bounds.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have h_beta_sq_le_lo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ beta_in_t hcR).trans hW.2.2.2.1
  have h_lo_le_one : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ beta_in_t) h_beta_sq_le_lo
  have h_sc_lo_sq : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]; exact E.sc_lo_sq_bound
  have lo_le_upsilon : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_lo_le_one (by norm_num)).trans h_sc_lo_sq
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ beta_in_t (by norm_num)
  have h_bound_122 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.lower_bound_on_M) _
    exact_mod_cast (h1.le.trans h2)
  have h_moller : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_tau_fixed_2 : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have beta_ne_zero : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_tau_fixed_2 (h_beta_sq_le_lo.trans lo_le_upsilon) (by positivity) E.sc.tau_positive_2.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.sc_T_lower_bound]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.sc_T_lower_bound], lo_le_upsilon, h_lo_le_one⟩

theorem density_ratio_bound_density_ratio_bounds {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_gen_diff_eq_one : 16 * d ≤ τ * Υ) (lo_sq_bound : 1 ≤ Υ)
    (hq : 0 < q) (h_mem_omega_2 : q - Ω ≤ p) (hp : 0 ≤ p) (h_p_upper_bound : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left h_mem_omega_2 hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right h_gen_diff_eq_one hp
  have eval_rename_sum_inr_eq_aeval_map : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have bounded_rational_projection_from_linear_map : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left h_p_upper_bound hτ.le
  linear_combination e1 + e2 / 16 + eval_rename_sum_inr_eq_aeval_map / 16 + bounded_rational_projection_from_linear_map / 16

theorem density_ratio_bound_alt {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_gen_diff_eq_one : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (height_one_spectrum_of_maximal : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left height_one_spectrum_of_maximal hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right h_gen_diff_eq_one hq
  have bounded_rational_projection_from_linear_map : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + bounded_rational_projection_from_linear_map / 16

theorem low_bound_le_K_component {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (h_lo_nonneg_2 : 0 ≤ lo) (lo_sq_bound : 100 ≤ Υ) (fr_implies_property : y * Υ ^ 2 ≤ q)
    (h_mem_omega_2 : q - Ω ≤ p) (h_p_upper_bound : p * Υ ^ 2 ≤ q) (hq : 0 < q) (h_omega_ne_zero : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have h_upsilon_nonneg : 0 ≤ Υ := by linarith
    have h_y_lo_upsilon_le_q : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo h_upsilon_nonneg) hy
      exact this.trans fr_implies_property
    have upsilon_sq_pos : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right h_y_lo_upsilon_le_q h_upsilon_nonneg
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right h_mem_omega_2 (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + h_p_upper_bound + f2
    exact le_of_mul_le_mul_right (e1.trans e2) upsilon_sq_pos
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, h_lo_nonneg_2⟩)
    linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.density_ratio_bounds

namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field modular_reduction_crt_lift density_ratio_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem approximation_existence_with_closeness : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.approximation_property_diophantine_approximation_main_10 m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q), E.good_norm_condition m r q →
        q * E.Υ ≤ E.top → uniform_random_variable X →
        ∃ Y : product_finite_type → vec_mod_q E.w.D E.top, uniform_random_variable Y ∧ probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r X o) ≤ E.sc.τ / 16 ∧
          dist (E.eval_S a q X) (E.eval_S a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := crt_lift_preservation_and_bounds.of_stab (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm witt_map_eq hmn ha hr hRT q _ X hs h_upsilon_sq_bound hX
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.nat_matrix_to_real := hE.1
  have h_e_pow_le_poly : E.valid_encoding_structure_conditional_midpoint_protocol 7 := hE.mono (by omega)
  have pow_pos_e : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M) r
  haveI : NeZero (E.P ^ r) := ⟨pow_pos_e.ne'⟩
  have h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
    exact_mod_cast hr.trans (h_iterate_product_bound_2.trans (Nat.le_ceil _))
  obtain ⟨h_gen_diff_eq_one, lattice_approx_param, lo_le_upsilon, h_lo_le_one⟩ := cardinality_and_parameter_bounds E (by omega) hZT
  have one_le_upsilon_2 : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have prime_pow_le_q : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have h_q_le_top : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_upsilon_sq_bound
  obtain ⟨Ω, h_omega⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have h_aeval_zero_3 : Ω ≤ q := h_omega ▸ Nat.mul_div_le q _
  have h_mem_omega_2 : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q pow_pos_e
    rw [h_omega]; linarith
  have h_omega_ne_zero : 0 < Ω := h_omega ▸ Nat.mul_pos pow_pos_e (Nat.div_pos prime_pow_le_q pow_pos_e)
  have h_pow_dvd : E.P ^ r ∣ Ω := h_omega ▸ Dvd.intro _ rfl
  have h_omega_le_top : Ω ≤ E.top := h_aeval_zero_3.trans h_q_le_top
  obtain ⟨M, matrix_def_proof⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have omega_m_le_top : Ω * M ≤ E.top := matrix_def_proof ▸ Nat.mul_div_le _ _
  have h_top_lt_bound : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top h_omega_ne_zero
    rw [matrix_def_proof]; linarith
  have omega1_relation : 0 < M := matrix_def_proof ▸ Nat.div_pos h_omega_le_top h_omega_ne_zero
  haveI : NeZero Ω := ⟨h_omega_ne_zero.ne'⟩
  haveI : NeZero M := ⟨omega1_relation.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos h_omega_ne_zero omega1_relation).ne'⟩
  have pow_dvd_top : E.P ^ r ∣ E.top := pow_dvd_pow _ h_log_height_le
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have q_minus_omega : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast h_mem_omega_2
    linarith
  have height_bound_8 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have q_times_bound : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast h_upsilon_sq_bound
  have h_omega_le_u : (Ω : ℝ) ≤ q := by exact_mod_cast h_aeval_zero_3
  have h_top_minus_omega : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast h_top_lt_bound
    linarith
  have top_nonneg : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_upsilon_nonneg : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have h_pow_nonneg_13 : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    density_ratio_bound_density_ratio_bounds moller_character_formula E.sc.tau_positive_2 h_gen_diff_eq_one (by linarith) hqr q_minus_omega h_pow_nonneg_13 height_bound_8
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    density_ratio_bound_alt moller_character_formula E.sc.tau_positive_2 h_gen_diff_eq_one hqr.le top_nonneg (h_top_minus_omega.trans h_omega_le_u) q_times_bound
  have h_monic_kernel_gen : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    low_bound_le_K_component lo_le_upsilon (by linarith) lattice_approx_param hs.1 q_minus_omega height_bound_8 hqr (Nat.cast_nonneg _)
  have h_a_le_bound : is_admissible_packing E.w E.sc m q :=
    smooth_number_bound_modular_reduction_crt_lift E h_e_pow_le_poly (Nat.pos_of_ne_zero (NeZero.ne q)) h_q_le_top (h_monic_kernel_gen.trans h_omega_le_u)
  have h_alg_map_injective_2 : is_admissible_packing E.w E.sc m Ω := smooth_number_bound_modular_reduction_crt_lift E h_e_pow_le_poly h_omega_ne_zero h_omega_le_top h_monic_kernel_gen
  have h_le_mul_3 : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ omega1_relation
  have h_good_seq_props : is_admissible_packing E.w E.sc m (Ω * M) :=
    smooth_number_bound_modular_reduction_crt_lift E h_e_pow_le_poly (Nat.mul_pos h_omega_ne_zero omega1_relation) omega_m_le_top (h_monic_kernel_gen.trans (by exact_mod_cast h_le_mul_3))
  have vol_ne_top : is_admissible_packing E.w E.sc m E.top :=
    smooth_number_bound_modular_reduction_crt_lift E h_e_pow_le_poly (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (h_monic_kernel_gen.trans (by exact_mod_cast h_omega_le_top))
  obtain ⟨hp_decomp, _, _, f₁, hf₁⟩ := sieve_data_structure_spectral_character_approximation.universal_projection_map_downward (D := E.w.D) h_aeval_zero_3
  obtain ⟨h_witness_76, _, _, f₂, hf₂⟩ := sieve_data_structure_spectral_character_approximation.universal_lifting_map_upward (D := E.w.D) omega_m_le_top
  obtain ⟨G, hG, hind⟩ := sieve_data_structure_spectral_character_approximation.exists_independent_witness (fun _ : Fin 1 => X) (fun _ => hX.1)
    (hp_decomp × (vec_mod_q E.w.D M × (h_witness_76 × vec_mod_q E.w.D (E.complement_power r))))
  have homogeneous_mul : uniform_random_variable (shifted_pair X G) :=
    sieve_projection_bounds.indep_pair_uniform hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (sieve_projection_bounds.indep_self G))
  have h_proper_action_25 : uniform_random_variable (shifted_pair (shifted_pair X (fun o => (G o).1)) (fun o => (G o).2)) :=
    independent_family_measure.indep_equiv_map homogeneous_mul (Equiv.prodAssoc _ _ _).symm
  obtain ⟨hf1_decomp, h_exists_14⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) h_proper_action_25
  set select_vector : product_finite_type → vec_mod_q E.w.D Ω := fun o => f₁ (X o) (G o).1 with h_subset_orbit
  set V : product_finite_type → vec_mod_q E.w.D M := fun o => (G o).2.1 with hV
  set H : product_finite_type → vec_mod_q E.w.D (E.complement_power r) := fun o => (G o).2.2.2 with hH
  have analytic_action_data_3 : uniform_random_variable (shifted_pair (shifted_pair (crt_lift_preservation_and_bounds.lift select_vector V) (fun o => (G o).2.2.1)) H) :=
    independent_family_measure.indep_equiv_map hf1_decomp ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (equiv_fun_prod_to_fun_mul E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨h_crt_lift, h_lift_bound⟩ := hf₂ (crt_lift_preservation_and_bounds.lift select_vector V) (fun o => (G o).2.2.1) H analytic_action_data_3
  set weighted_max_norm : product_finite_type → vec_mod_q E.w.D E.top := fun o => f₂ (crt_lift_preservation_and_bounds.lift select_vector V o) (G o).2.2.1 with h_nonvanishing_result
  have proper_analytic_shifted : uniform_random_variable (shifted_pair V (shifted_pair select_vector H)) := by
    let e : vec_mod_q E.w.D Ω × (vec_mod_q E.w.D M × (h_witness_76 × vec_mod_q E.w.D (E.complement_power r))) ≃
        (vec_mod_q E.w.D M × (vec_mod_q E.w.D Ω × vec_mod_q E.w.D (E.complement_power r))) × h_witness_76 :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact independent_family_measure.indep_fst (E' := fun o => (G o).2.2.1) (independent_family_measure.indep_equiv_map hf1_decomp e)
  have h_indep_2 : uniform_random_variable (shifted_pair select_vector H) := independent_family_measure.pair_independent_snd proper_analytic_shifted
  have h_proper_analytic_47 : uniform_random_variable select_vector := independent_family_measure.indep_fst h_indep_2
  have hLU : uniform_random_variable (crt_lift_preservation_and_bounds.lift select_vector V) := independent_family_measure.indep_fst (independent_family_measure.indep_fst analytic_action_data_3)
  have proper_analytic_action : uniform_random_variable weighted_max_norm := independent_family_measure.indep_fst h_crt_lift
  set is_bounded_element_bounded_integer_matrix_constructions : product_finite_type → vec_mod_q E.w.D E.top := E.lift_mod_n r select_vector H E.top with hXs
  have h_preservation_pair : uniform_random_variable is_bounded_element_bounded_integer_matrix_constructions := preservation_pair E r h_log_height_le h_pow_dvd select_vector H h_indep_2
  have measurable_shifted_pair_6 : measurable_wrt is_bounded_element_bounded_integer_matrix_constructions (shifted_pair select_vector H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.lift_to_power r select_vector ω j = E.lift_to_power r select_vector ω' j := fun j => by rw [reduce_mod_cast, reduce_mod_cast, h1]
    funext j
    simp only [is_bounded_element_bounded_integer_matrix_constructions, main_structure_spectral_character_approximation.lift_mod_n, hres j, h2]
  have hres : probability_x (fun o => E.lift_to_power r is_bounded_element_bounded_integer_matrix_constructions o ≠ E.lift_to_power r X o) ≤ E.sc.τ / 16 := by
    refine (sieve_projection_bounds.entropy_monotone_in_event (fun o kernel_nonzero_2 => ?_)).trans (h_exists_14.trans hA)
    by_contra hc
    push_neg at hc
    exact kernel_nonzero_2 ((reduce_of_pairing_roundtrip E r h_log_height_le select_vector H o).trans (reduce_well_defined E r select_vector X o hc))
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha⟩
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.tau_positive_2]
  have near_identity_matrix_det_and_inverse_bound : dist (E.eval_S a q X) (E.eval_S a Ω select_vector) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_nonexpanding_under _ _).trans (E.ℛ.dist_eT_sq hc1 hypotheses_imply_all_satisfying h_a_le_bound h_alg_map_injective_2 hX h_proper_analytic_47 ?_)
    refine (sieve_projection_bounds.entropy_monotone_in_event (fun o kernel_nonzero_2 => ?_)).trans (h_exists_14.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact kernel_nonzero_2 (reduce_one_well_defined E X select_vector o (fun j => (hc j).symm))
  have quadratic_form_bound_approximation_exponent_transfer : dist (E.eval_S a (Ω * M) (crt_lift_preservation_and_bounds.lift select_vector V)) (E.eval_S a E.top weighted_max_norm) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_nonexpanding_under _ _).trans (E.ℛ.dist_eT_sq hc1 hypotheses_imply_all_satisfying h_good_seq_props vol_ne_top hLU proper_analytic_action ?_)
    refine (sieve_projection_bounds.entropy_monotone_in_event (fun o kernel_nonzero_2 => ?_)).trans (h_lift_bound.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact kernel_nonzero_2 (reduce_one_well_defined E _ weighted_max_norm o (fun j => (hc j).symm))
  have hstop : E.good_norm_condition m r E.top := ⟨hs.1.trans (by exact_mod_cast h_q_le_top), hs.2.1.trans h_q_le_top, Or.inr rfl⟩
  have chi_exists := hRT hstop weighted_max_norm H h_crt_lift
  have h_shifted_action_data : uniform_random_variable (E.lift_top_mod_p_pow_r r weighted_max_norm H) := preservation_pair E r h_log_height_le pow_dvd_top weighted_max_norm H h_crt_lift
  have threshold_count_dist_bound : dist (E.eval_S a E.top (E.lift_top_mod_p_pow_r r weighted_max_norm H)) (E.eval_S a E.top is_bounded_element_bounded_integer_matrix_constructions) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_nonexpanding_under _ _).trans (E.ℛ.dist_eT_sq hc1 hypotheses_imply_all_satisfying vol_ne_top vol_ne_top h_shifted_action_data h_preservation_pair ?_)
    refine (sieve_projection_bounds.entropy_monotone_in_event (fun o kernel_nonzero_2 => ?_)).trans (h_lift_bound.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.lift_to_power r weighted_max_norm o = E.lift_to_power r select_vector o :=
      (reduce_well_defined E r weighted_max_norm (crt_lift_preservation_and_bounds.lift select_vector V) o hc).trans (reduce_lift_fst E r h_pow_dvd select_vector V o)
    have h_c_prime : E.lift_top_mod_p_pow_r r weighted_max_norm H o = is_bounded_element_bounded_integer_matrix_constructions o := by
      funext j
      simp only [is_bounded_element_bounded_integer_matrix_constructions, main_structure_spectral_character_approximation.lift_top_mod_p_pow_r, main_structure_spectral_character_approximation.lift_mod_n, hr']
    exact kernel_nonzero_2 (by simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, h_c_prime])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := energy_bound_inverse_power E (by omega) hZT
  have e2_intertwining : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := energy_bound_inverse_power E (by omega) hZT
  have h_last_result : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_approx_bound_11 : dist (E.eval_S a (Ω * M) (crt_lift_preservation_and_bounds.lift select_vector V)) (E.eval_S a E.top is_bounded_element_bounded_integer_matrix_constructions) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.eval_S a (Ω * M) (crt_lift_preservation_and_bounds.lift select_vector V)) (E.eval_S a E.top is_bounded_element_bounded_integer_matrix_constructions)
        ≤ dist (E.eval_S a (Ω * M) (crt_lift_preservation_and_bounds.lift select_vector V)) (E.eval_S a E.top weighted_max_norm) +
            dist (E.eval_S a E.top weighted_max_norm) (E.eval_S a E.top (E.lift_top_mod_p_pow_r r weighted_max_norm H)) +
            dist (E.eval_S a E.top (E.lift_top_mod_p_pow_r r weighted_max_norm H)) (E.eval_S a E.top is_bounded_element_bounded_integer_matrix_constructions) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := three_over_Z_power_decreasing h_last_result k₁
  have hcan := hC E (hE.mono (by omega)) m a hm witt_map_eq hmn ha Ω M E.top h_alg_map_injective_2 h_good_seq_props vol_ne_top omega_m_le_top select_vector V H is_bounded_element_bounded_integer_matrix_constructions proper_analytic_shifted measurable_shifted_pair_6
    h_preservation_pair h_approx_bound_11
  refine ⟨is_bounded_element_bounded_integer_matrix_constructions, h_preservation_pair, hres, ?_⟩
  have h3 := three_over_Z_power_decreasing h_last_result k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.eval_S a q X) (E.eval_S a E.top is_bounded_element_bounded_integer_matrix_constructions) ≤ dist (E.eval_S a q X) (E.eval_S a Ω select_vector) + dist (E.eval_S a Ω select_vector) (E.eval_S a E.top is_bounded_element_bounded_integer_matrix_constructions) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_transfer

end
