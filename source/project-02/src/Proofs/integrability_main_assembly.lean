import Proofs.bounded_height_approximation
import Proofs.diophantine_approx_main
import Proofs.lattice_valuation_power_bound
import Proofs.integrability_main_assembly_2
import Proofs.complex_integral_ratio_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.sieve_data_structure_sieve_approximation_bounds_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial algebraic_independence_bounding
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem integrable_min_of_integrable {α : Type} [has_nat_size α] {f g : α → ℝ} (hf : admissible_growth fun a => mk_positive_real (f a)) (hg : admissible_growth fun a => mk_positive_real (g a)) :
    admissible_growth fun a => mk_positive_real (min (f a) (g a)) := (hf.prod_mk_2 hg).of_size_dominated fun a => by
  rcases min_choice (f a) (g a) with h | h <;> rw [h]
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

theorem integrable_pow_half {α : Type} [has_nat_size α] {f : α → ℝ} {g : α → ℕ} (hf : admissible_growth f) (hg : admissible_growth g) (h : ∀ a, 1 ≤ f a) :
    admissible_growth fun a => f a ^ ((g a : ℝ) / 2) := (hf.real_rpow_nat hg).of_abs_le_dominated fun a => by
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h a) (half_le_self (Nat.cast_nonneg _))

theorem integrable_min_expression : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real =>
    mk_positive_real (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))) := by
  have h1 := admissible_growth.nat_to_real_inverse_is_bounded fun p : ℕ × ℕ × ℕ × positive_real => p.1
  have h2 := admissible_growth.nat_to_real_inverse_is_bounded fun p : ℕ × ℕ × ℕ × positive_real => p.2.2.1
  have h3 : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => p.2.2.2.val⁻¹ := admissible_growth.measurable_inv_val_of_positive_real (by fun_prop)
  have h4 : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => (p.1 : ℝ) := by fun_prop
  have h5 : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => (p.2.2.1 : ℝ) := by fun_prop
  refine integrable_min_of_integrable (admissible_growth.measurable_inv_of_measurable ?_ ?_) (admissible_growth.measurable_inv_of_measurable ?_ ?_) <;> simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact admissible_growth.real_mul (by fun_prop) h2
  · exact ((admissible_growth.const _).real_mul h3).real_mul h5
  · exact ((admissible_growth.const _).real_mul h1).real_mul ((admissible_growth.const _).real_mul h2)
  · exact ((admissible_growth.const _).real_mul h4).real_mul ((admissible_growth.const _).real_mul h5)

theorem main_implication_integrability_main_assembly (hV : Val.entropy_admissibility) (hIP : complex_embedding_frame_bound) (h_bound_65 : complex_integral_min_ratio_bound_diophantine_approximation_main_8) : diophantine_approximation_bound_diophantine_approximation_main_8 := by
  obtain ⟨c₁, t₁, hIP⟩ := hIP
  obtain ⟨c₂, t₂, h_bound_65⟩ := h_bound_65
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1)) 0 * ((p.1 : ℝ) ^ 2 *
    max (c₂ (mk_positive_real (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))))) 0 + 1) ^ ((p.2.2.1 : ℝ) / 2),
    admissible_growth.real_mul (by fun_prop) (integrable_pow_half (admissible_growth.real_add (admissible_growth.real_mul (by fun_prop)
      ((t₂.comp integrable_min_expression).max_of_two (.const _))) (.const _)) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)),
    fun N₀ N w δ hδ => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hIP N₀ N w
  by_cases h_eval_eq_one : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨_, rfl, ?_⟩
    intro K _ _ _ X s b hB total_coeff_degree hN hw
    exfalso
    apply h_eval_eq_one
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, valuation_bound_submodule_2⟩ := h_eval_eq_one
  have h_partial_choice : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_reduction_bound : (0 : ℝ) < N₀ := by exact_mod_cast valuation_bound_submodule_2
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have moller_character_formula : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, e₂, hA₂⟩ := h_bound_65 d moller_character_formula
  set A₁' := max A₁ 0 with a1_def
  set A₂' := max A₂ 0 with max_a2_def
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with b_def
  have h_a1_nonneg : 0 ≤ A₁' := le_max_right _ _
  have a_'_nonneg : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), by rw [b_def, max_a2_def, a1_def, e₁, e₂], ?_⟩
  clear e₁ e₂
  intro K _ _ _ X s b hB total_coeff_degree hN hw σ r R φ hφ h_bound_56 lt_max_right q hq
  have hfin : FiniteDimensional dual_algebraic_closure_Q⟮X.x⟯ K := (hV.index_indicator dual_algebraic_closure_Q K X s b hB).2.1
  have pfaffian_as_determinant_of_submatrix := hB.two
  have hrR : r ≤ R := by
    have kernel_nonzero : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (lt_max_right.2 ⟨0, by omega⟩ ⟨1, by omega⟩ kernel_nonzero).1.trans (lt_max_right.2 _ _ kernel_nonzero).2
  have hr : 0 < r := lt_max_right.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set carlson_lucks_ideal : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with quotient_group_bound
  have h_nonneg_carlson_lucks : 0 ≤ carlson_lucks_ideal := by positivity
  have existence_special_eigenvector : ∀ T : ℂ, ∀ χ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : dual_algebraic_closure_Q) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (carlson_lucks_ideal * ∑ i, g i T) := by
    intro T χ
    have frame_derivative_formula : (fun a => ‖χ.1.1 (algebraMap dual_algebraic_closure_Q K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB total_coeff_degree hN hw χ.1.1 r R φ hφ (frame_derivative_formula ▸ h_bound_56) (frame_derivative_formula ▸ lt_max_right)
    have hρ : ‖χ.1.1 (X.x - algebraMap dual_algebraic_closure_Q K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨h_delta_bound_3, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hi _ rfl
    rw [hρ] at h_delta_bound_3 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have aeval_homogeneous_scaling_span_integrality_transcendence : ‖χ.1.1 ((q : dual_algebraic_closure_Q) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ carlson_lucks_ideal * g i T := by
          have hbd' := homogeneous_poly_eval_bound_galois_valuation_analytic_structure.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact character_bound_and_exponent_inequality.scaled_y0 hw (norm_nonneg _) h_delta_bound_3 hr hR h_a1_nonneg (abs_nonneg _)
            moller_character_formula.le (min_le_right _ _) hbd'
      _ ≤ carlson_lucks_ideal * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) h_nonneg_carlson_lucks
  have h_pairing_le_n0 : degree_2 X ≤ N₀ := by omega
  have h_factorization_11 : ∀ T : ℂ, (∑' χ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : dual_algebraic_closure_Q) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (carlson_lucks_ideal * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 X.x = T},
          ENNReal.ofReal (carlson_lucks_ideal * ∑ i, g i T) := ENNReal.tsum_le_tsum (existence_special_eigenvector T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := character_bound_and_exponent_inequality.char_poly_eval_bound σ X.x T
          have h2 : (finrank dual_algebraic_closure_Q⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast h_pairing_le_n0
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (carlson_lucks_ideal * ∑ i, g i T) =
      ENNReal.ofReal carlson_lucks_ideal * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul h_nonneg_carlson_lucks, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have lp_element_measurable : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have finrank_eq_3 : (N₀ : ℝ) * carlson_lucks_ideal * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have h_size_bound_9 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have zero_character_bounded_denominator : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have house_pow_le_pow_house := Real.rpow_le_one zero_character_bounded_denominator hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        carlson_lucks_ideal * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have h_moller_cond : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le h_size_bound_9
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * carlson_lucks_ideal * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * carlson_lucks_ideal * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = carlson_lucks_ideal * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ carlson_lucks_ideal * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [b_def]
          linarith
      _ ≤ 1 := hsplit ▸ house_pow_le_pow_house
  unfold smooth_proper_integral_curve.lindelof_integral
  calc ∫⁻ T : ℂ, ∑' χ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : dual_algebraic_closure_Q) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (carlson_lucks_ideal * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono h_factorization_11
    _ = (N₀ : ENNReal) * ENNReal.ofReal carlson_lucks_ideal * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => lp_element_measurable i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal carlson_lucks_ideal * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * carlson_lucks_ideal * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * carlson_lucks_ideal) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal finrank_eq_3
    _ = 1 := ENNReal.ofReal_one

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3.sieve_data_structure_sieve_approximation_bounds_3

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.diophantine_approximation_main_3

theorem opaque_prop_implication_chain_i : implication_chain_i_transcendence_main_implications := fun g =>
  sieve_data_structure_sieve_approximation_bounds_3.main_implication_integrability_main_assembly g.val (sieve_data_structure_sieve_approximation_bounds_3.hypotheses_imply_integrability_main_assembly g.val (sieve_data_structure_sieve_approximation_bounds_3.lattice_valuation_frame_power_bound g.def_X g.val bounded_eval_degree_bound_result) (valuation_reduction_properties g.def_X g.val) core_prop_six_hypotheses_implication)
    sieve_data_structure_sieve_approximation_bounds_3.complex_integral_min_ratio_bound_integrability_main_assembly

end bounded_height_framework.algebraic_independence_bounding
