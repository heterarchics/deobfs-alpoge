import Proofs.number_field_height_approx
import Proofs.ideal_power_valuation_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module bounded_height_framework.height_bound_monomial_system
open scoped nonZeroDivisors

namespace approximation_constant_bounds

variable {F : Type} [Field F] [NumberField F]

theorem house_bounded_by_infinite_places_approximation_constant_bounds_3 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F :=
  div_nonneg bounded_height_framework.independent_pair_structure.ideal_power_valuation_bounds.log_discriminant_nonneg_ideal_power_valuation_bounds_3 (Nat.cast_nonneg _)

theorem log_le : Real.log (approximation_constant F) ≤ 2 * height_offset F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := house_degree_nonneg (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [approximation_constant, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, height_offset]
  push_cast
  nlinarith

theorem house_degree_at_least_two : 2 ≤ approximation_constant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp house_degree_nonneg
  have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [approximation_constant]
  nlinarith

end approximation_constant_bounds

open bounded_height_framework.independent_pair_structure.ideal_power_valuation_bounds approximation_constant_bounds in
theorem hypothesis_chain_1_holds : approximation_constant_bounds := by
  intro h_intro_5 F _ _ n A hA hfin hn
  classical
  have quadratic_form_real_part_nonnegativity : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (log_abs_norm_maximal_ideal_pos w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have sum_abs_nonneg : 0 ≤ ∑ᶠ w, n w := finsum_nonneg quadratic_form_real_part_nonnegativity
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ height_offset F :=
    add_nonneg (by linarith [Real.log_nonneg moller_column_decomposition]) (house_degree_nonneg (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases h_one_le_t_pow : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : log_house (1 : 𝓞 F) = 0 := by
        rw [log_house, max_eq_left (house_bounded_by_infinite_places_approximation_constant_bounds_3 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [h_one_le_t_pow] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => exists_element_exact_ideal_power_ideal_power_valuation_bounds_3 w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have h_j_le_integral : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => j_squared_eq_neg_one (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have h_one_le_rpow : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have H_product_rule : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have h_wronskian_norm_pos : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr j_squared_eq_neg_one
  obtain ⟨u', hu', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_intro_5 F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) h_wronskian_norm_pos
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, H_product_rule, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := ideal_power_membership_modulo _ _ (ha w) (ha' w) (hy w hw)
    apply ideal_power_membership_modulo _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (h_j_le_integral w hw hj)
  have h_place_bound : ∀ w : InfinitePlace F, w (z : F) ≤ approximation_constant F * N₀ := by
    intro w
    have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_one_le_t_pow
  have norm_nonneg_z : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have complex_sign_to_zmod2 : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => finite_place_value_from_ideal_power w z _ (hzw w hw).1 (hzw w hw).2
  have nonvanishing_log_representation : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [complex_sign_to_zmod2 w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (quadratic_form_real_part_nonnegativity w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have h_det_norm_lower_bound : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => ceil_mul_inequalities hA (hpos w hw) (log_abs_norm_maximal_ideal_pos w)
  have from_membership : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := log_abs_norm_maximal_ideal_pos w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, norm_nonneg_z, ?_, ?_, ?_, ?_⟩
  · have h_log_norm_eq_2 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [left_kernel_of_one_minus_eps, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := abs_norm_ge_two_ramification_finiteness w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (h_det_norm_lower_bound w hw)
    have hμ := house_degree_at_least_two (F := F)
    have hlh : log_house z ≤ Real.log (approximation_constant F) + Real.log N₀ := by
      rw [log_house, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (house_bounded_by_infinite_places_approximation_constant_bounds_3 _ _ h_place_bound))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h_log_norm_eq_2 hd.le
    linarith [log_le (F := F)]
  · intro w hw
    obtain ⟨h_w_mem_t, transfer_prop_a⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [complex_sign_to_zmod2 w h_w_mem_t]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := abs_norm_ge_two_ramification_finiteness w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [nonvanishing_log_representation w h_w_mem_t]
      exact (hb w h_w_mem_t).1
  · intro w hw
    by_cases h_w_mem_t : w ∈ T
    · right
      have transfer_prop_a : k w = 1 := by
        have := from_membership w h_w_mem_t
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨h_w_mem_t, by omega⟩)
      refine ⟨by rw [complex_sign_to_zmod2 w h_w_mem_t, transfer_prop_a, pow_one], ?_⟩
      have := (hb w h_w_mem_t).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from transfer_prop_a] at this
      simpa using this
    · left
      by_contra h
      exact h_w_mem_t (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨h_w_mem_t, transfer_prop_a⟩ := Finset.mem_filter.mp hw
          rw [nonvanishing_log_representation w h_w_mem_t]
          exact (hb w h_w_mem_t).2.2 transfer_prop_a
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [quadratic_form_real_part_nonnegativity w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
