module
public import Proofs.galois_field_major_prop
public import Proofs.galois_rational_approximation
public import Proofs.fourier_coefficient_bound
public import Proofs.fourth_root_bound
public import Proofs.large_sieve_local
public import Proofs.regularity_error_bound
public import Proofs.rational_approx_existence
public import Proofs.field_ext_decoding_bound
public import Proofs.field_galois_approximation_transfer
public import Proofs.reduction_mod_prime_power
public import Proofs.projection_module_properties
public import Proofs.house_bound_representation
public import Proofs.basis_repr_gauss_sum
public import Proofs.sqrt_log_growth_bounds
public import Proofs.weighted_prime_exception
public import Proofs.approximation_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field


set_option maxHeartbeats 800000 in
theorem galois_field_main_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ AuxiliaryDataStructure ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => f μ / l.toNNReal) β (fun _ => q₀) B e →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) β (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * AuxiliaryDataStructure ^ c)
      (e + 10 / S) := by
  obtain ⟨W_divisibility_four, hW⟩ := field_galois_rat_approximation L
  refine ⟨W_divisibility_four + 1, ?_⟩
  intro w ω β S G AuxiliaryDataStructure l B e k b q q₀ _ _ f hreg supported_by_k_3 hL2 hLc h_log_le_4 log_witness_bound h_tower_2 linear_le_tower hfm hfl hfμ bilinear_form_sub_left hPl k_at_least_three algebra_map_mem_2 h_poly_eval
    h_logb_mul_log hbq h_log_inverse_eq hB he hq₀ has_fderiv_series L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1.1
  have hω : w.monotone_predicate_le ω := hreg.2.1
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 w.card_D_pos
  have moller_column_decomposition : 1 ≤ d := by
    have := w.card_D_pos
    rw [hd]
    exact_mod_cast this
  have h_card_le_bound_3 : d ≤ w.supported_by_K_only := w.card_D_le_bound
  have h_finrank_le_s : AuxiliaryDataStructure ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero W_divisibility_four)) hLc
  have h_sum_in_span : d ≤ S := by linarith
  have kernel_nonzero : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero
  have l_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_tower_2
  have hb2 : 2 ≤ b := by
    have h1 := h_poly_eval P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h7 : (7 : ℝ) ≤ P₀ := by
      have h1 := hPl P₀ hP₀
      have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
        calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
          _ ≤ (S ^ 60) ^ 2 := by gcongr
          _ ≤ l ^ 2 := by gcongr
      have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
      linarith
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have integral_valued_implies_bounded_denominator : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have h_log_house_bound_6 : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := h_log_house_bound_6.2; omega⟩
  have h_card_bound_6 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have h_not_in_m : Measurable a₀ := hfm.div_const _
  have key_result_4 : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set h_zero_smul : saturation_set → uniform_ball w.D q := L' ()
  have l_pos : proper_analytic_action_data h_zero_smul := equiv_preserves_valid_config hL' (Equiv.funUnique Unit (uniform_ball w.D q))
  obtain ⟨X, Y, hXY, hm⟩ := decomposition_independence_bound (w.ext_galois_basis β) (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) h_log_house_bound_6.1 hbq
    hq₀ rfl l_pos
  have h_det_unit : proper_analytic_action_data fun o (_ : Unit) => X o := equiv_preserves_valid_config (joint_valid_implies_component_valid hXY) (Equiv.funUnique Unit (uniform_ball w.D q₀)).symm
  have h_continuous_on_4 := has_fderiv_series (fun _ => X) h_det_unit
  obtain ⟨y, f₀, hy, hf₀, h_rat_bound_3, h_rat_bound_2⟩ : ∃ (y : w.W.M.F) (f₀ : Nat.Primes → ℝ), w.IsRat y (100 * AuxiliaryDataStructure ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : saturation_set → ZMod ((P : ℕ) ^ 1), w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) E (w.twisted_module_map β X) →
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.convolution_decomposition_under_partition P a₀ (distribution_concentration_property (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have h_smooth_nonneg : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₀) := by
      refine ⟨fun P _ => ⟨fun _ => bounded_measurable_integrable_additive_combinatorics_sieve h_not_in_m ⟨1, key_result_4⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [zero_or_gamma_selector, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast key_result_4 μ
          linarith
        · simp only [zero_or_gamma_selector, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := log_witness_bound P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have param_size_degree_bound : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun (_ : Unit) => q₀) := by
      have b_le_q0 : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have h_q0_leq_q_sq : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have zero_character_bounded_denominator : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log zero_character_bounded_denominator (by exact_mod_cast h_q0_leq_q_sq)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h0 : 0 ≤ Real.log q₀ := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₀))
        have h2 : Real.log q₀ ≤ 2 * S ^    (1 / 4 : ℝ) := by linarith
        have h3 := algebraic_inequality_bounds.x_times_fourth_root_bound         hS (le_trans moller_column_decomposition h_card_le_bound_3) hreg.2.2
        have h4 : d * Real.log q₀ ≤ w.supported_by_K_only * (2 * S ^ (1 / 4 : ℝ)) :=
          mul_le_mul h_card_le_bound_3 h2 h0 (by linarith)
        rw [← hd]
        linarith
      · have h1 := h_poly_eval P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast b_le_q0
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have valuation_subring_integral := field_ext_transfer_bound w (β := β) (by linarith) hω h_smooth_nonneg param_size_degree_bound h_det_unit
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.is_rat_trunc hreg valuation_subring_integral (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) h_continuous_on_4 (ν := Real.sqrt AuxiliaryDataStructure)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type_n_sum_unit_collapse]
        have h_e_eq_zero : proper_analytic_action_data (E ()) := equiv_preserves_valid_config hE (Equiv.funUnique Unit _)
        rw [w.omega_is_good.type1_sum_equals_type0_with_composed_embedding (h_card_bound_6 P hP) h_not_in_m ⟨1, key_result_4⟩ h_e_eq_zero]
        exact le_trans (w.fourier_coefficient_sqrt_log_bound P h_not_in_m key_result_4 (convex_finset_sum_and_digit_independence.digit_preserves_equidistribution h_e_eq_zero Nat.one_pos))
          (Real.sqrt_le_sqrt (log_witness_bound P hP)))
    obtain ⟨y, f₀, hy, hf₀, h_rat_bound_3, h_rat_bound_2⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.mono (asymptotic_growth_and_power_bounds.sqrt_log_growth_bound hS hL2 h_log_le_4) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, h_rat_bound_3, fun P hP E hE => ?_⟩
    have h := h_rat_bound_2 P hP (fun _ => E) (implies_unit hE)
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type_n_sum_unit_collapse] at h
    dsimp only at h
    rwa [w.omega_is_good.type1_sum_equals_type0_with_composed_embedding (h_card_bound_6 P hP) h_not_in_m ⟨1, key_result_4⟩ hE.1] at h
  have h_complex_sign : ∀ P ∈ ω.S, ∃ E E₀ : saturation_set → ZMod ((P : ℕ) ^ 1), proper_analytic_action_data (pair_height_add E E₀) ∧
      Indep E₀ (pair_height_add h_zero_smul E) ∧ w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) E (w.twisted_module_map β h_zero_smul) ∧ w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) E₀ (w.twisted_module_map β Y) ∧
      ∀ v : ℕ, v < k → w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.twisted_module_map β (w.elementary_row_map β X fun o => -(v : 𝓞 L) * w.twisted_module_map β Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have hrd : ∀ a : 𝓞 L, w.gamma_existence_2 P 1 a = w.ring_hom_map P hSp 1 a := fun a => w.reduction_congruence_equiv hSp 1 a
    have hPb := h_poly_eval P hP
    have h_one_le_pow_22 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb (w.ring_hom_map P hSp 1)
    have build_W_prime_M_F_from_E : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : AuxiliaryDataStructure ^ 2 ≤ l ^ 2 := by
        have : AuxiliaryDataStructure ≤ l := le_trans h_finrank_le_s (le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_tower_2)
        gcongr
      nlinarith [algebra_map_mem_2, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have hm1 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
    have moller_character_formula : (0 : ℝ) ≤ d := by linarith
    refine ⟨E, E₀, h1, h2, ⟨joint_valid_implies_component_valid h1, ?_⟩, ⟨pairwise_indep_proj_right h1, ?_⟩, fun v boolean_component_weight => ⟨?_, ?_⟩⟩
    · simp only [hrd]
      refine le_trans h3 ?_
      rw [hm1, ← hd]
      exact algebraic_inequality_bounds.dx_over_b_bound (by linarith) hP0 (le_trans hPb hqb) moller_character_formula h_sum_in_span hP0.le (by linarith)
    · simp only [hrd]
      refine le_trans h4 ?_
      rw [hm1, ← hd]
      have h := algebraic_inequality_bounds.dx_over_b_bound (x := 3 * (P : ℝ)) (by linarith) hP0 hPb moller_character_formula h_sum_in_span (by linarith)
        (by linarith)
      calc 3 * d * (P : ℝ) / b = d * (3 * (P : ℝ)) / b := by ring
        _ ≤ delta_i S := h
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact joint_valid_implies_component_valid (equiv_preserves_valid_config h1 e)
    · simp only [hrd]
      have reduction_coordinate_height_dichotomy := h5 v boolean_component_weight.le
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at reduction_coordinate_height_dichotomy
      refine le_trans reduction_coordinate_height_dichotomy ?_
      rw [hm1, ← hd]
      exact algebraic_inequality_bounds.dx_over_b_bound (by linarith) hP0 hPb moller_character_formula h_sum_in_span (by positivity) (by linarith)
  obtain ⟨u, g, hu, hg, independent_on_Z, hgm⟩ := hW w ω β S G AuxiliaryDataStructure l B (e + 1 / S) (100 * AuxiliaryDataStructure ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y
    y f₀ hreg supported_by_k_3 hL2 (asymptotic_growth_and_power_bounds.power_monotone_decrease (by linarith) hLc) h_log_le_4 log_witness_bound h_tower_2 linear_le_tower hfm hfl hfμ bilinear_form_sub_left hPl
    k_at_least_three algebra_map_mem_2 (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q))
      h_log_inverse_eq)
    hB (by have := asymptotic_growth_and_power_bounds.inverse_le_sqrt_bound (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ h_rat_bound_3 h_rat_bound_2 (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := h_complex_sign P hP
      exact ⟨E, E₀, h1, h5⟩)
  have h_loc_zmod_lift : Loc (w.twisted_module_map β h_zero_smul) := w.loc_preserved_under_map_field_sieve_construction (β := β) l_pos.1
  have is_localization : Loc (w.twisted_module_map β Y) := w.loc_preserved_under_map_field_sieve_construction (β := β) (pairwise_indep_proj_right hXY).1
  have upper_bound_le_f : ∀ μ, upper_bound_function_additive_combinatorics_sieve k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have is_K : Measurable (upper_bound_function_additive_combinatorics_sieve k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have h_measurable_a1 : Measurable a₁ := is_K.div_const _
  have a2_measurable : Measurable a₂ := (hfm.sub is_K).div_const _
  have a1_le_one : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (upper_bound_le_f μ) bot_le) (key_result_4 μ)
  have h_mu_le_one : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (key_result_4 μ)
  choose central_idempotent_structure h_idempotent_10 hp1 hp2 hp3 nonneg_eight_m0 p_ge_five using h_complex_sign
  set gl_lift_valuation_cover : Unit ⊕ Unit → saturation_set → 𝓞 L := Sum.elim (fun _ => w.twisted_module_map β h_zero_smul) (fun _ => w.twisted_module_map β Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → saturation_set → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => central_idempotent_structure P hP) (fun _ => h_idempotent_10 P hP) else fun _ _ => 0 with implies_euclidean_plane
  have h_gamma_bound_5 : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (zero_or_gamma_selector γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
    by_cases hm0 : m = 0
    · simp only [zero_or_gamma_selector, hm0, if_true]
      have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
      linarith
    · simp only [zero_or_gamma_selector, hm0, if_false]
      simp; linarith
  have iterated_tower_bounds_3 : w.chain_and_tails_property ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₂) P)) gl_lift_valuation_cover := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact h_loc_zmod_lift
      | inr _ => exact is_localization
    · simp; linarith
    · cases α with
      | inl _ => exact bounded_measurable_integrable_additive_combinatorics_sieve h_measurable_a1 ⟨1, a1_le_one⟩
      | inr _ => exact bounded_measurable_integrable_additive_combinatorics_sieve a2_measurable ⟨1, h_mu_le_one⟩
    · cases α with
      | inl _ => exact h_gamma_bound_5 a₁ a1_le_one m μ
      | inr _ => exact h_gamma_bound_5 a₂ h_mu_le_one m μ
    · have := log_witness_bound P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => central_idempotent_structure P hP) (fun _ => h_idempotent_10 P hP), implies_sum (hp3 P hP) (nonneg_eight_m0 P hP) (hp1 P hP)⟩
  have analytic_approx_3 : w.chain_and_tails_property ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₁) (fun _ => w.twisted_module_map β h_zero_smul) := by
    refine ⟨fun _ => h_loc_zmod_lift, ?_, fun P hP => ⟨fun _ => bounded_measurable_integrable_additive_combinatorics_sieve h_measurable_a1 ⟨1, a1_le_one⟩, fun _ m μ =>
      h_gamma_bound_5 a₁ a1_le_one m μ, ?_, ⟨fun _ => central_idempotent_structure P hP, implies_unit (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · have := log_witness_bound P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have galois_hom_nonneg : 0 ≤ delta_i S := by unfold delta_i; positivity
  have implies_euclidean_plane : ∀ P ∈ ω.S, w.valid_modular_assignment P 1 (4 * delta_i S) (E2 P) gl_lift_valuation_cover := by
    intro P hP
    have h := implies_sum (hp3 P hP) (nonneg_eight_m0 P hP) (hp1 P hP)
    show w.valid_modular_assignment P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => central_idempotent_structure P hP) (fun _ => h_idempotent_10 P hP) else fun _ _ => 0) gl_lift_valuation_cover
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have h_final_bound : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P => dist (w.truncated_composition_in_kernel P u)
      (w.omega_is_good.cone_module_from_family P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (central_idempotent_structure P hP) (h_idempotent_10 P hP) (hp1 P hP) (p_ge_five P hP)
    show dist _ (w.omega_is_good.cone_module_from_family P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => central_idempotent_structure P hP) (fun _ => h_idempotent_10 P hP)
      else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type_n_sum_sumtype_split]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.omega_is_good.type1_sum_equals_type0_with_composed_embedding (h_card_bound_6 P hP) h_measurable_a1 ⟨1, a1_le_one⟩ (joint_valid_implies_component_valid (hp1 P hP)),
      w.omega_is_good.type1_sum_equals_type0_with_composed_embedding (h_card_bound_6 P hP) a2_measurable ⟨1, h_mu_le_one⟩ (pairwise_indep_proj_right (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have h_diag_product : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have seven_div_s_le : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have h_log_nonneg_3 : 0 ≤ Real.log Q := Real.log_nonneg h_q_plus_one_bound
  have h_log_eq : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) h_log_inverse_eq
  have h_divisibility_cond := asymptotic_growth_and_power_bounds.fourth_root_le_linear (S := S) (by linarith)
  have h_power_mono_decrease : AuxiliaryDataStructure ^ W_divisibility_four ≤ S := asymptotic_growth_and_power_bounds.power_monotone_decrease (by linarith) hLc
  have h_one_le_pow_3 : 1 ≤ AuxiliaryDataStructure ^ W_divisibility_four := one_le_pow₀ (by linarith)
  have h_smooth_number_bound : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_tower_2
  have h_val_relation : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have h_is_integral_19 : ∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast upper_bound_le_f μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (bilinear_form_sub_left μ h0)
        have h3 := upper_bound_le_f μ
        rw [h0] at h3
        have h2 : upper_bound_function_additive_combinatorics_sieve k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (upper_bound_function_additive_combinatorics_sieve k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have commutator_in_r : 2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left commutator_in_r h_log_nonneg_3
    have h2 := mul_le_mul_of_nonneg_right h_log_eq (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left h_divisibility_cond (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have h_bounded_2 : B + Real.log Q * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * AuxiliaryDataStructure ^ W_divisibility_four ≤ 4 * G := by
    have h2 : l * AuxiliaryDataStructure ^ W_divisibility_four ≤ l * S := mul_le_mul_of_nonneg_left h_power_mono_decrease (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h_smooth_number_bound (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → saturation_set → ZMod ((P : ℕ) ^ 1)),
      w.valid_modular_assignment P 1 (delta_i S) (Sum.elim E E') (Sum.elim (fun _ => w.twisted_module_map β h_zero_smul) (fun _ => w.twisted_module_map β Y)) ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o (_ : Unit) => w.twisted_module_map β h_zero_smul o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => central_idempotent_structure P hP, fun _ => h_idempotent_10 P hP, implies_sum (hp3 P hP) (nonneg_eight_m0 P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : h_zero_smul o = h_zero_smul o' := congrArg Prod.fst h
      have h2 : central_idempotent_structure P hP o = central_idempotent_structure P hP o' := congrArg Prod.snd h
      simp only [pair_height_add, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1, h2]
  have h_approx_bound_6 := w.main_counting_simplified hreg iterated_tower_bounds_3 hu le_rfl E2 implies_euclidean_plane hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) h_final_bound
  have h_annulus_bound := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.drop (a := fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector a₂) (V := fun _ => w.twisted_module_map β h_zero_smul) (V' := fun _ => w.twisted_module_map β Y)
    hreg iterated_tower_bounds_3 analytic_approx_3 hind h_bounded_2 (by linarith) h_approx_bound_6
  have hV : (fun α o => inv_apply_2 (w.ext_galois_basis β) (L' α o)) = fun (_ : Unit) => w.twisted_module_map β h_zero_smul := by
    funext α
    rfl
  rw [hV]
  refine h_annulus_bound.mono ?_ ?_
  · have h_self_pow : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) h_tower_2
    have hA : l ≤ l * AuxiliaryDataStructure ^ W_divisibility_four := le_mul_of_one_le_right (by linarith) h_one_le_pow_3
    have etale_lifting_3 := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * AuxiliaryDataStructure ^ W_divisibility_four)
    rw [pow_succ AuxiliaryDataStructure W_divisibility_four]
    have p_adic_instances : l * (AuxiliaryDataStructure ^ W_divisibility_four * AuxiliaryDataStructure) = l * AuxiliaryDataStructure ^ W_divisibility_four * AuxiliaryDataStructure := by ring
    rw [p_adic_instances]
    linarith
  · exact le_of_eq (by ring)

end additive_combinatorics_sieve.Field.field_galois_approximation
