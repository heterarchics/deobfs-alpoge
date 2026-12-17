module

public import Proofs.probabilistic_independence_bounds_3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure lipschitz_at_zero (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  realized_L_lipschitz : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem hom_coeq_real (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem div_toNNReal_coeq (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem hom_indicator_lipschitz_homomorphism_fiber_function_2 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace lipschitz_at_zero
variable (h : lipschitz_at_zero k f)
include h
theorem continuous_2 : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.realized_L_lipschitz ω ω').continuous
theorem hom_zero_gamma_hom_lipschitz_continuity_properties_2 (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem hom_lipschitz_in_gamma (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [hom_coeq_real hμ.le, hom_coeq_real hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.realized_L_lipschitz _ _) hμ.le).trans_eq ?_
  rw [div_toNNReal_coeq hμ.le, div_toNNReal_coeq hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem hom_preserves_property_hom_lipschitz_continuity_properties_2 (hγ : measurable_bdd_above_condition p γ) : measurable_bdd_above_condition p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous_2.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have realized_L_lipschitz := h.hom_lipschitz_in_gamma (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.hom_zero_gamma_hom_lipschitz_continuity_properties_2 (γ := 0) rfl] at realized_L_lipschitz
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at realized_L_lipschitz
  exact (NNReal.coe_le_coe.1 realized_L_lipschitz).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem hom_additive_disjoint_hom_lipschitz_continuity_properties_2 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem hom_commutes_with_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end lipschitz_at_zero

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def lift_to_extended_index (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - limit_delta_constant_weight N ω) / 2
open Classical in
def distance_p1X_2L (ω : ℝ≥0) : ℝ≥0 := if frobenius_endomorphism_exists N ω s = t then limit_delta_constant_weight N ω else 0

theorem count_upper_bound_lipschitz_homomorphism_fiber_function (ω : ℝ≥0) : limit_delta_constant_weight N ω ≤ N.card * ω := by simpa using limit_sum_bound N fun _ => ω
theorem delta_constant_weight_at_zero_is_zero : limit_delta_constant_weight N 0 = 0 := by simpa using count_upper_bound_lipschitz_homomorphism_fiber_function N 0
theorem count_lipschitz (ω ω' : ℝ≥0) : |(limit_delta_constant_weight N ω : ℝ) - limit_delta_constant_weight N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using limit_lipschitz_bound_probabilistic_independence_bounds N (fun _ => ω) fun _ => ω'
theorem real_eq_card_mul_omega_minus_defect_div_two (ω : ℝ≥0) : (lift_to_extended_index N ω : ℝ) = (N.card * ω - limit_delta_constant_weight N ω) / 2 := by
  simp [lift_to_extended_index, NNReal.coe_sub (count_upper_bound_lipschitz_homomorphism_fiber_function N ω)]
theorem card_property_lipschitz_homomorphism_fiber_function_2 : lipschitz_at_zero N.card (lift_to_extended_index N) where
  zero := by simp [lift_to_extended_index]
  realized_L_lipschitz ω ω' := by
    have h₁ := abs_le.1 (count_lipschitz N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [real_eq_card_mul_omega_minus_defect_div_two, real_eq_card_mul_omega_minus_defect_div_two, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem lipschitz_bound_lipschitz_homomorphism_fiber_function {ω ω' : ℝ≥0} (h : frobenius_endomorphism_exists N ω s ≠ frobenius_endomorphism_exists N ω' s) : (limit_delta_constant_weight N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have realized_L_lipschitz := (abs_le.1 (count_lipschitz N ω ω')).2
  rcases distinct_weights_separation N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [limit_delta_constant_weight, e]; positivity
    · rwa [show limit_delta_constant_weight N ω' = 0 from e, NNReal.coe_zero, sub_zero] at realized_L_lipschitz
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem card_property_lipschitz_homomorphism_fiber_function_3 : lipschitz_at_zero N.card (distance_p1X_2L N s t) where
  zero := by simp [distance_p1X_2L, delta_constant_weight_at_zero_is_zero]
  realized_L_lipschitz ω ω' := by
    unfold distance_p1X_2L
    split_ifs with h h' h'
    · exact count_lipschitz N ω ω'
    · simpa using lipschitz_bound_lipschitz_homomorphism_fiber_function N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using lipschitz_bound_lipschitz_homomorphism_fiber_function N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem hom_nonzero_implies_evaluation (h : hom (distance_p1X_2L N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ frobenius_endomorphism_exists N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((card_property_lipschitz_homomorphism_fiber_function_3 N s t).hom_zero_gamma_hom_lipschitz_continuity_properties_2 e), by_contra fun e => h (by simp [hom, distance_p1X_2L, e])⟩
theorem decomposition_lipschitz_homomorphism_fiber_function_3 {ω : ℝ≥0} (h : 0 < limit_delta_constant_weight N ω → frobenius_endomorphism_exists N ω s = t) :
    distance_p1X_2L N s t ω = limit_delta_constant_weight N ω ∧ ∀ u, u ≠ t → distance_p1X_2L N s u ω = 0 := by
  rcases eq_zero_or_pos (limit_delta_constant_weight N ω) with e | e
  · simp [distance_p1X_2L, e]
  · exact ⟨by simp [distance_p1X_2L, h e], fun u hu => by simp [distance_p1X_2L, h e, hu.symm]⟩

theorem hom_sum_formula (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (lift_to_extended_index N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (distance_p1X_2L N s u) γ μ = 0) ∧
      hom (lift_to_extended_index N) γ μ + hom (distance_p1X_2L N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(card_property_lipschitz_homomorphism_fiber_function_2 N).hom_zero_gamma_hom_lipschitz_continuity_properties_2 h, (card_property_lipschitz_homomorphism_fiber_function_3 N s _).hom_zero_gamma_hom_lipschitz_continuity_properties_2 h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := formula_for_large_card N (γ μ / μ.toNNReal) (by rw [div_toNNReal_coeq pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, div_toNNReal_coeq pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := decomposition_lipschitz_homomorphism_fiber_function_3 N s s fun e => congrFun (r.2 e) s
  have b : hom (lift_to_extended_index N) γ μ = μ.toNNReal := by
    have : lift_to_extended_index N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [real_eq_card_mul_omega_minus_defect_div_two, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, hom_coeq_real pos.le, g.1, r.1, div_toNNReal_coeq pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem nat_lt_seven_injective_zmod_p {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem p_card_eq_three : (small_primes_finset p).card = 3 := by
  rw [small_primes_finset, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast nat_lt_seven_injective_zmod_p hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast nat_lt_seven_injective_zmod_p hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast nat_lt_seven_injective_zmod_p hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem six_ne_two_onepoint_zmod_p : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  nat_lt_seven_injective_zmod_p hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem six_two_decomposition (ω : ℝ≥0) :
    distance_p1X_2L (small_primes_finset p) (6 : ZMod p) (6 : ZMod p) ω + distance_p1X_2L (small_primes_finset p) (6 : ZMod p) (2 : ZMod p) ω = limit_delta_constant_weight (small_primes_finset p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → distance_p1X_2L (small_primes_finset p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (limit_delta_constant_weight (small_primes_finset p) ω) with e | e
  · simp [distance_p1X_2L, e]
  rcases at_six_is_six_or_two ω hp e with h | h
  · have g := decomposition_lipschitz_homomorphism_fiber_function_3 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (six_ne_two_onepoint_zmod_p hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := decomposition_lipschitz_homomorphism_fiber_function_3 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (six_ne_two_onepoint_zmod_p hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem quadratic_form_main_multivariable_approximation {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ frobenius_endomorphism_exists (small_primes_finset p) ω s = s := by
  have card := p_card_eq_three hp
  rcases le_total ω 1 with h | h
  · have r := formula_for_large_card (small_primes_finset p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := formula_for_card_three (small_primes_finset p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem upper_bound_lipschitz_homomorphism_fiber_function {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (limit_delta_constant_weight (small_primes_finset p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast five_times_le_three_omega (small_primes_finset p) ω (p_card_eq_three hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
