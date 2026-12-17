import Proofs.lattice_quotient_measure
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace bounded_height_framework.algebraic_number_theory_minkowski

variable {F : Type*} [Field F] [NumberField F]

def mixed_space_approximation_set (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}

private theorem metric_ball_iff_norm_at_place {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp

private theorem volume_of_metric_ball_in_mixed_space {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convex_body_lt_eq_metric_ball (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]

theorem fundamental_domain_volume_bound_algebraic_number_theory_minkowski_3 {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (mixed_space_approximation_set I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with d_finrank
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with h_n_def
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
        fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with h_k_def
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with rho_def
  have hρ : 0 < ρ := by positivity
  have h_power_eq : (6 * ρ) ^ d = K := by
    rw [rho_def, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := ideal_element_counting_bound hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε h_epsilon_bound_3 => ?_⟩
  set R : ℝ := ρ / ε with h_rho_def
  have h_r_nonneg : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp h_epsilon_bound_3
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, h_factorization_4⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with set_a_def
  have h_eps_rho_pos : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with filter_set
  set group_action_lie_algebra := fundamentalDomain (latticeBasis F) with group_action_lie_alg
  set T := hfin.toFinset.erase 0 with newton_map
  have hsub : mixed_space_approximation_set I ε ∩ group_action_lie_algebra ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ group_action_lie_algebra) := by
    rintro x ⟨⟨a, haI, ha0, b, h_b_in_ideal, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← h_k_def, ← h_power_eq] at h
      have reduction_coordinate_height_dichotomy := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, h_b_in_ideal, ?_⟩, hxF⟩
    · rw [h_rho_def, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [metric_ball_iff_norm_at_place]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (mixed_space_approximation_set I ε ∩ group_action_lie_algebra) with m_def
  have reduce_polynomial_identity_to_S : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ group_action_lie_algebra)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ group_action_lie_algebra) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, h_succ_le_pow_two⟩ := Finset.mem_erase.mp ha
          exact fractional_ideal_volume_bound hI (hfin.mem_toFinset.mp h_succ_le_pow_two).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with h_c_def
  have log_bound : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume group_action_lie_algebra) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume group_action_lie_algebra)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume group_action_lie_algebra) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume group_action_lie_algebra)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [filter_set, volume_of_metric_ball_in_mixed_space h_eps_rho_pos]
  have h_volume := volume_fundamentalDomain_latticeBasis F
  have h_vol_ne_top : volume group_action_lie_algebra ≠ ⊤ := by rw [group_action_lie_alg, h_volume]; finiteness
  have h_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top h_vol_ne_top (measure_mono Set.inter_subset_right)
  set vol_to_real := (volume group_action_lie_algebra).toReal with h_vol_def
  have is_valuation_ring : vol_to_real = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [h_vol_def, group_action_lie_alg, h_volume]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have h_w_pos_3 : 0 < vol_to_real := by rw [is_valuation_ring]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have discr_eq_pow : vol_to_real ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [is_valuation_ring, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have finrank_eq_2 := ENNReal.toReal_mono (by finiteness) log_bound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal h_eps_rho_pos.le, ENNReal.toReal_ofReal h_r_nonneg.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at finrank_eq_2
  rw [← h_vol_def] at finrank_eq_2
  set right_mul_end := m.toReal with h_right_mul_def
  have h_abs_m_eq : 0 ≤ right_mul_end := ENNReal.toReal_nonneg
  have h_nonneg_ratio : ε * ρ * R = ρ ^ 2 := by rw [h_rho_def]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := h_power_eq
    rw [h_k_def, mul_pow] at this
    have h_radical_pos : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h_radical_pos, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, h_nonneg_ratio, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at finrank_eq_2
  have hnum := convex_body_factor_inequality F
  rw [← h_c_def, ← d_finrank] at hnum
  have v_le_bound_expr : right_mul_end * vol_to_real * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have h_pow_pos_5 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left finrank_eq_2 h_pow_pos_5.le]
  have h_integral_bound : right_mul_end * vol_to_real * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right v_le_bound_expr (by positivity)
  have h_aux_3 : 2 * right_mul_end < vol_to_real := by
    have h_pow_pos_5 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * right_mul_end * vol_to_real * 36 ^ d < vol_to_real * vol_to_real * 36 ^ d := by
      rw [← discr_eq_pow] at h_integral_bound
      have hV2 : 0 < vol_to_real ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * right_mul_end) * (vol_to_real * 36 ^ d) < vol_to_real * (vol_to_real * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have module_hom : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) h_ne_top
  rw [← ENNReal.toReal_lt_toReal module_hom h_vol_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact h_aux_3

end bounded_height_framework.algebraic_number_theory_minkowski

end

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem fractional_ideal_abs_norm_place_bound {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (corollary_Q : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
        w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact corollary_Q ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr corollary_Q
  set J := I⁻¹ * S with left_kernel_of_one_minus_eps
  have hIJ : I * J = S := by rw [left_kernel_of_one_minus_eps, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have j0_nontrivial : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => j0_nontrivial (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact boolean_component_weight w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

end bounded_height_framework.algebraic_number_theory_minkowski

end
