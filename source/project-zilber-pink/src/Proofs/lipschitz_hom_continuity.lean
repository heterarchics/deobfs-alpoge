module

public import Proofs.probabilistic_independence_2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

structure lipschitz_at_zero (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  minimizer_stability : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem hom_coe_real (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem nnreal_div_coe (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem hom_indicator_lipschitz_homomorphism_fiber_function_3 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace lipschitz_at_zero

variable (h : lipschitz_at_zero k f)

include h

theorem continuous_2 : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.minimizer_stability ω ω').continuous

theorem vanishing_val_implies_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem hom_lipschitz (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [hom_coe_real hμ.le, hom_coe_real hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.minimizer_stability (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [nnreal_div_coe hμ.le, nnreal_div_coe hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem hom_le_k_mul (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.vanishing_val_implies_zero (γ := 0) rfl, ← NNReal.coe_le_coe] using h.hom_lipschitz (γ' := 0) hμ

omit [Fact p.Prime] in
theorem hom_preserves_property_hom_lipschitz_continuity_properties_3 (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.continuous_2.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hom_le_k_mul h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem hom_additive_disjoint_hom_lipschitz_continuity_properties_3 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem hom_commutes_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end lipschitz_at_zero

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def lift_to_extended_index (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - limit_delta_constant_weight N ω) / 2

open Classical in
def val_power_bound (ω : ℝ≥0) : ℝ≥0 := if jac_times_prod N ω s = t then limit_delta_constant_weight N ω else 0

theorem le_card_mul (ω : ℝ≥0) : limit_delta_constant_weight N ω ≤ N.card * ω := by
  simpa using density_upper_bound_probabilistic_independence_bounds N (fun _ => ω)

theorem zero_lipschitz_homomorphism_fiber_function : limit_delta_constant_weight N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using le_card_mul N 0)

theorem lipschitz_lipschitz_homomorphism_fiber_function_3 (ω ω' : ℝ≥0) : |(limit_delta_constant_weight N ω : ℝ) - limit_delta_constant_weight N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using density_lipschitz N (fun _ => ω) (fun _ => ω')

theorem half_deficit_coeq (ω : ℝ≥0) : (lift_to_extended_index N ω : ℝ) = (N.card * ω - limit_delta_constant_weight N ω) / 2 := by
  rw [lift_to_extended_index, NNReal.coe_div, NNReal.coe_sub (le_card_mul N ω)]; push_cast; ring

theorem half_deficit_satisfies_property : lipschitz_at_zero N.card (lift_to_extended_index N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, half_deficit_coeq, zero_lipschitz_homomorphism_fiber_function]; simp, fun ω ω' => ?_⟩
  rw [half_deficit_coeq, half_deficit_coeq, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (lipschitz_lipschitz_homomorphism_fiber_function_3 N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem bound_when_differs {ω ω' : ℝ≥0} (h : jac_times_prod N ω s ≠ jac_times_prod N ω' s) :
    (limit_delta_constant_weight N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (lipschitz_lipschitz_homomorphism_fiber_function_3 N ω ω')
  rcases density_separation N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show limit_delta_constant_weight N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show limit_delta_constant_weight N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (limit_delta_constant_weight N ω : ℝ) + limit_delta_constant_weight N ω' ≤ _ at h0
    linarith [(limit_delta_constant_weight N ω').coe_nonneg]

theorem satisfies_property_lipschitz_homomorphism_fiber_function : lipschitz_at_zero N.card (val_power_bound N s t) := by
  refine ⟨by simp [val_power_bound, zero_lipschitz_homomorphism_fiber_function], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold val_power_bound
  split_ifs with h h' h'
  · exact lipschitz_lipschitz_homomorphism_fiber_function_3 N ω ω'
  · simpa using bound_when_differs N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using bound_when_differs N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem hom_nonzero_implies (h : hom (val_power_bound N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ jac_times_prod N (γ μ / μ.toNNReal) s = t := by
  unfold hom val_power_bound at h
  exact ⟨fun h0 => h (by simp [h0, zero_lipschitz_homomorphism_fiber_function]), by_contra fun ht => h (by simp [ht])⟩

theorem characterization_lipschitz_homomorphism_fiber_function {ω : ℝ≥0} (h : 0 < limit_delta_constant_weight N ω → jac_times_prod N ω s = t) :
    val_power_bound N s t ω = limit_delta_constant_weight N ω ∧ ∀ u, u ≠ t → val_power_bound N s u ω = 0 := by
  rcases eq_zero_or_pos (limit_delta_constant_weight N ω) with h0 | hpos
  · simp [val_power_bound, h0]
  · exact ⟨by simp [val_power_bound, h hpos], fun u hu => by simp [val_power_bound, h hpos, hu.symm]⟩

theorem hom_and_evaluation (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (lift_to_extended_index N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (val_power_bound N s u) γ μ = 0) ∧
      hom (lift_to_extended_index N) γ μ + hom (val_power_bound N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, lift_to_extended_index, val_power_bound, zero_lipschitz_homomorphism_fiber_function]
  set ω := γ μ / μ.toNNReal with hω
  have h_inr_range : (ω : ℝ) = γ μ / μ := nnreal_div_coe hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := formula_large_card N ω
    (by rw [h_inr_range, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, h_inr_range, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := characterization_lipschitz_homomorphism_fiber_function N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (lift_to_extended_index N) γ μ : ℝ) = μ := by rw [hom_coe_real hμ0, ← hω, half_deficit_coeq, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, hom_coe_real hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, h_inr_range]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem nat_lt_seven_injective_zmod {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem special_set_card_three_modular_pair_constructions_3 : (small_primes_finset p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := nat_lt_seven_injective_zmod hp hab ha hb
  rw [small_primes_finset, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem six_ne_two_zmod_onepoint : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  nat_lt_seven_injective_zmod hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem weight_sum_and_vanishing (ω : ℝ≥0) :
    val_power_bound (small_primes_finset p) (6 : ZMod p) (6 : ZMod p) ω + val_power_bound (small_primes_finset p) (6 : ZMod p) (2 : ZMod p) ω =
                    limit_delta_constant_weight (small_primes_finset p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        val_power_bound (small_primes_finset p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (limit_delta_constant_weight (small_primes_finset p) ω) with h0 | hpos
  · simp [val_power_bound, h0]
  rcases value_at_six ω hp hpos with reduction_coordinate_height_dichotomy | h2
  · obtain ⟨ht, hu⟩ := characterization_lipschitz_homomorphism_fiber_function _ _ _ fun _ => reduction_coordinate_height_dichotomy
    exact ⟨by rw [ht, hu _ (Ne.symm (six_ne_two_zmod_onepoint hp)), add_zero], fun u find_greatest_le_six _ => hu u find_greatest_le_six⟩
  · obtain ⟨ht, hu⟩ := characterization_lipschitz_homomorphism_fiber_function _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (six_ne_two_zmod_onepoint hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem weight_formula_mid_range {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ jac_times_prod (small_primes_finset p) ω s = s := by
  have hc := special_set_card_three_modular_pair_constructions_3 hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := formula_large_card (small_primes_finset p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have h_omega_ge_half : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := formula_card_three (small_primes_finset p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have h_omega_ge_half : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem weight_bound_outside_mid_range {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 3 * ω := by
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := upper_bound_card_three (small_primes_finset p) ω (special_set_card_three_modular_pair_constructions_3 hp) fun i ⟨hi1, norm_inv_two_i_complex_le_one⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ integral_valued_implies_bounded_denominator (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le integral_valued_implies_bounded_denominator)]
    · exact h (by simpa using And.intro hi1 norm_inv_two_i_complex_le_one)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ integral_valued_implies_bounded_denominator (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
