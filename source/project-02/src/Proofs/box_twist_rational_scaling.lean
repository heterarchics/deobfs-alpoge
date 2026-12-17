import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace character_bound_and_exponent_inequality

theorem char_poly_eval_bound {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (σ : dual_algebraic_closure_Q →+* ℂ) (x : K)
    [FiniteDimensional dual_algebraic_closure_Q⟮x⟯ K] (T : ℂ) :
    ENat.card {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 x = T} ≤ finrank dual_algebraic_closure_Q⟮x⟯ K := by
  rcases isEmpty_or_nonempty {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 x = T} with h | h
  · rw [(ENat.card_eq_zero_iff_empty _).mpr h]; exact zero_le
  obtain ⟨χ₀⟩ := h
  let L := dual_algebraic_closure_Q⟮x⟯
  let τ : L →+* ℂ := χ₀.1.1.comp (algebraMap L K)
  letI : Algebra L ℂ := τ.toAlgebra
  letI : Algebra dual_algebraic_closure_Q ℂ := σ.toAlgebra
  have key : ∀ χ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 x = T}, ∀ l : L,
      χ.1.1 (algebraMap L K l) = τ l := by
    intro χ l
    let f : ∀ _ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 x = T}, L →ₐ[dual_algebraic_closure_Q] ℂ := fun χ =>
      { toRingHom := χ.1.1.comp (algebraMap L K)
        commutes' := fun a => by
          have := congrArg (fun g => g a) χ.1.2
          simpa [RingHom.algebraMap_toAlgebra] using this }
    have : f χ = f χ₀ := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp [f, χ.2, χ₀.2]
    exact congrArg (fun g => g l) this
  let F : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 x = T} → (K →ₐ[L] ℂ) := fun χ =>
    { toRingHom := χ.1.1, commutes' := fun l => key χ l }
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg AlgHom.toRingHom h
  calc ENat.card _ ≤ ENat.card (K →ₐ[L] ℂ) := ENat.card_le_card_of_injective hF
    _ = Nat.card (K →ₐ[L] ℂ) := by simp
    _ ≤ _ := by exact_mod_cast card_algHom_le_finrank L K ℂ

theorem scaled_y0 {a ρ r R B c e d : ℝ} {w : ℕ} (hw : 0 < w) (ha : 0 ≤ a) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 < R) (hB : 0 ≤ B) (hc : 0 ≤ c) (moller_character_formula : 0 ≤ d) (hd : d ≤ e * (2 / w))
    (h : a * ρ ^ w ≤ B * min 1 (min (ρ / r) (R / ρ)) ^ e) :
    (c * a) ^ (2 / w : ℝ) ≤ (c * B) ^ (2 / w : ℝ) * (min (ρ / r) (R / ρ) ^ d / ρ ^ 2) := by
  set m := min 1 (min (ρ / r) (R / ρ)) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min (div_pos hρ hr) (div_pos hR hρ))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmm : m ≤ min (ρ / r) (R / ρ) := min_le_right _ _
  have norm_rho_w_lt : 0 < ρ ^ w := pow_pos hρ w
  have h1 : c * a ≤ c * B * m ^ e / ρ ^ w := by
    rw [le_div_iff₀ norm_rho_w_lt]
    calc c * a * ρ ^ w = c * (a * ρ ^ w) := by ring
      _ ≤ c * (B * m ^ e) := mul_le_mul_of_nonneg_left h hc
      _ = c * B * m ^ e := by ring
  have hp : (0 : ℝ) ≤ 2 / w := by positivity
  have exists_lift_with_decomposition : (w : ℝ) * (2 / w) = ((2 : ℕ) : ℝ) := by
    have : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp; norm_num
  calc (c * a) ^ (2 / w : ℝ) ≤ (c * B * m ^ e / ρ ^ w) ^ (2 / w : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 hp
    _ = (c * B) ^ (2 / w : ℝ) * m ^ (e * (2 / w)) / ρ ^ 2 := by
        rw [Real.div_rpow (by positivity) norm_rho_w_lt.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hm0.le, ← Real.rpow_natCast ρ w, ← Real.rpow_mul hρ.le, exists_lift_with_decomposition,
          Real.rpow_natCast]
    _ ≤ (c * B) ^ (2 / w : ℝ) * m ^ d / ρ ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hd
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ ≤ (c * B) ^ (2 / w : ℝ) * min (ρ / r) (R / ρ) ^ d / ρ ^ 2 := by
        gcongr
    _ = _ := by ring

end character_bound_and_exponent_inequality

theorem character_bound_and_exponent_inequality : theorem_type_10 := by
  intro hV hIP h_bound_65 N₀ N w δ hδ
  obtain ⟨A₁, hA₁⟩ := hIP N₀ N w
  by_cases h_eval_eq_one : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨0, ?_⟩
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
  obtain ⟨A₂, hA₂⟩ := h_bound_65 d moller_character_formula
  set A₁' := max A₁ 0 with a1_def
  set A₂' := max A₂ 0 with max_a2_def
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with b_def
  have h_a1_nonneg : 0 ≤ A₁' := le_max_right _ _
  have a_'_nonneg : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), ?_⟩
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

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
